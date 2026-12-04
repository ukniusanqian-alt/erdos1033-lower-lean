module

public import Erdos1033Lower.Density

/-!
# Erdős 1033, lower bound: graphs induced on a finite set of vertices

For a boolean adjacency matrix `A` on `V` and a finite set `S` of vertices we work with the graph
induced on `S` without changing the vertex type: `dS A S v` is the number of neighbours of `v` in
`S` and `E2 A S` is twice the number of edges inside `S`.

* `E2_erase`: deleting a vertex `v ∈ S` removes `dS A S v` edges.
* `mantel_on`: Mantel's theorem for the graph induced on `S`.
* `density_on`: the density theorem (`Density.lean`) for the graph induced on `S`.
-/

open Finset

@[expose] public noncomputable section

namespace Erdos1033Lower

variable {V : Type*}

/-- The number of neighbours of `v` inside `S`. -/
def dS (A : V → V → Bool) (S : Finset V) (v : V) : ℤ := ∑ w ∈ S, bi (A v w)

/-- Twice the number of edges inside `S`. -/
def E2 (A : V → V → Bool) (S : Finset V) : ℤ := ∑ v ∈ S, dS A S v

theorem dS_nonneg (A : V → V → Bool) (S : Finset V) (v : V) : 0 ≤ dS A S v :=
  Finset.sum_nonneg fun _ _ => bi_nonneg _

theorem dS_mono (A : V → V → Bool) {S T : Finset V} (h : S ⊆ T) (v : V) :
    dS A S v ≤ dS A T v :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => bi_nonneg _

/-- Deleting the vertex `v` from `S` removes exactly the `dS A S v` edges at `v`. -/
theorem E2_erase [DecidableEq V] (A : V → V → Bool) (hs : ∀ u v, A u v = A v u)
    (hi : ∀ u, A u u = false) {S : Finset V} {v : V} (hv : v ∈ S) :
    E2 A (S.erase v) = E2 A S - 2 * dS A S v := by
  have h1 : ∀ u, dS A (S.erase v) u = dS A S u - bi (A u v) := fun u =>
    Finset.sum_erase_eq_sub hv
  have h2 : ∑ u ∈ S, bi (A u v) = dS A S v := Finset.sum_congr rfl fun u _ => by rw [hs]
  have h3 : bi (A v v) = 0 := by rw [hi]; rfl
  unfold E2
  simp only [h1]
  rw [Finset.sum_erase_eq_sub hv, Finset.sum_sub_distrib, h2, h3]
  ring

/-- **Mantel's theorem** on a finite set of vertices: if `S` contains no triangle then it spans at
most `#S ^ 2 / 4` edges. -/
theorem mantel_on (A : V → V → Bool) (hs : ∀ u v, A u v = A v u) (S : Finset V)
    (hno : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬(A a b = true ∧ A a c = true ∧ A b c = true)) :
    2 * E2 A S ≤ (#S : ℤ) ^ 2 := by
  -- two adjacent vertices have disjoint neighbourhoods
  have hpair : ∀ v ∈ S, ∀ w ∈ S,
      bi (A v w) * (dS A S v + dS A S w) ≤ bi (A v w) * (#S : ℤ) := by
    intro v hv w hw
    cases hvw : A v w
    · simp [bi]
    · have hle : dS A S v + dS A S w ≤ (#S : ℤ) := by
        unfold dS
        rw [← Finset.sum_add_distrib]
        calc ∑ u ∈ S, (bi (A v u) + bi (A w u)) ≤ ∑ _u ∈ S, (1 : ℤ) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have := hno v hv w hw u hu
              cases hvu : A v u <;> cases hwu : A w u <;> simp_all [bi]
          _ = (#S : ℤ) := by simp
      simpa [bi] using hle
  -- the sum of squared degrees, counted along edges from both ends
  have h1 : ∑ v ∈ S, dS A S v ^ 2 = ∑ v ∈ S, ∑ w ∈ S, bi (A v w) * dS A S v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sq, ← Finset.sum_mul]
    rfl
  have h2 : ∑ v ∈ S, dS A S v ^ 2 = ∑ v ∈ S, ∑ w ∈ S, bi (A v w) * dS A S w := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [hs]
  have hsq : 2 * ∑ v ∈ S, dS A S v ^ 2 =
      ∑ v ∈ S, ∑ w ∈ S, bi (A v w) * (dS A S v + dS A S w) := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  have hle : 2 * ∑ v ∈ S, dS A S v ^ 2 ≤ (#S : ℤ) * E2 A S := by
    rw [hsq]
    calc ∑ v ∈ S, ∑ w ∈ S, bi (A v w) * (dS A S v + dS A S w)
        ≤ ∑ v ∈ S, ∑ w ∈ S, bi (A v w) * (#S : ℤ) :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => hpair v hv w hw
      _ = (#S : ℤ) * E2 A S := by
          simp only [E2, dS, ← Finset.sum_mul]
          ring
  have hcs : E2 A S ^ 2 ≤ (#S : ℤ) * ∑ v ∈ S, dS A S v ^ 2 := sq_sum_le_card_mul_sum_sq
  have hm : (0 : ℤ) ≤ (#S : ℤ) := Int.natCast_nonneg _
  by_contra hcon
  rw [not_le] at hcon
  have hEpos : 0 < E2 A S := by nlinarith
  have h3 : (#S : ℤ) * (2 * ∑ v ∈ S, dS A S v ^ 2) ≤ (#S : ℤ) * ((#S : ℤ) * E2 A S) :=
    mul_le_mul_of_nonneg_left hle hm
  have h4 : (#S : ℤ) ^ 2 * E2 A S < 2 * E2 A S * E2 A S := mul_lt_mul_of_pos_right hcon hEpos
  nlinarith

/-- The density theorem for the graph induced on a finite set `S`. -/
theorem density_on (A : V → V → Bool) (hs : ∀ u v, A u v = A v u) (hi : ∀ u, A u u = false)
    (S : Finset V)
    (hT : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, A a b = true → A a c = true → A b c = true →
      500 * (dS A S a + dS A S b + dS A S c) ≤ 703 * (#S : ℤ)) :
    5000 * E2 A S ≤ 2501 * (#S : ℤ) ^ 2 := by
  let A' : ↥S → ↥S → Bool := fun x y => A x y
  have hdeg : ∀ x : ↥S, deg A' x = dS A S x := fun x =>
    Finset.sum_coe_sort S fun w => bi (A x w)
  have h := density A' (fun u v => hs _ _) (fun u => hi _) (by
    intro a b c hab hac hbc
    rw [hdeg, hdeg, hdeg, Fintype.card_coe]
    exact hT a a.2 b b.2 c c.2 hab hac hbc)
  simp only [hdeg, Fintype.card_coe] at h
  rwa [Finset.sum_coe_sort S fun v => dS A S v] at h

end Erdos1033Lower
