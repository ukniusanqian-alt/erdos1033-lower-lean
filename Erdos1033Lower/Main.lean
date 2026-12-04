module

public import Erdos1033Lower.Mantel

/-!
# Erdős 1033, lower bound: vertex deletion and the main theorem

`exists_heavy_triangle`: a graph on `n ≥ 2000` vertices with more than `n² / 4` edges has a triangle
whose degrees sum to at least `(7/5) n`.

Proof (by contradiction). Put `s = ⌊n / 250⌋`, `M = n - s`, and delete, one at a time and at most
`s` times, a vertex whose degree inside the current vertex set `S` is at most `(47/100) #S`. Each
deletion increases `4 e(S) - #S²` by at least `(12 #S - 100) / 100`, which gives the invariant
`100 + (n - #S) (12 M - 100) ≤ 100 (4 e(S) - #S²)`.

* If the process stops early, every vertex of `S` has more than `(47/100) #S` neighbours in `S` and
  `S` spans more than `#S² / 4` edges, so by Mantel's theorem `S` contains a triangle; its degree
  sum is more than `(141/100) #S > (141/100) M ≥ (7/5) n`.
* If `s` vertices were deleted, `#S = M` and every triangle in `S` has degree sum (inside `S`) less
  than `(7/5) n ≤ (703/500) M`, so the density theorem gives `4 e(S) - M² ≤ M² / 2500`, which
  contradicts the invariant once `M ≥ 1544`.

`erdos_1033_lower_aux` translates this to `SimpleGraph (Fin n)`.
-/

open Finset

@[expose] public noncomputable section

namespace Erdos1033Lower

/-- A graph on `n ≥ 2000` vertices with more than `n² / 4` edges has a triangle whose degrees sum to
at least `(7/5) n`. -/
theorem exists_heavy_triangle {V : Type*} [Fintype V] (A : V → V → Bool)
    (hs : ∀ u v, A u v = A v u) (hi : ∀ u, A u u = false) (hn : 2000 ≤ Fintype.card V)
    (hE : (Fintype.card V : ℤ) ^ 2 < 2 * E2 A univ) :
    ∃ a b c, A a b = true ∧ A a c = true ∧ A b c = true ∧
      7 * (Fintype.card V : ℤ) ≤ 5 * (dS A univ a + dS A univ b + dS A univ c) := by
  classical
  by_contra hcon
  have hcon' : ∀ a b c, A a b = true → A a c = true → A b c = true →
      5 * (dS A univ a + dS A univ b + dS A univ c) < 7 * (Fintype.card V : ℤ) := by
    intro a b c hab hac hbc
    by_contra h
    exact hcon ⟨a, b, c, hab, hac, hbc, not_lt.1 h⟩
  clear hcon
  generalize hn_def : Fintype.card V = n at hn hE hcon'
  obtain ⟨s, M, hM, hs1, hs2⟩ : ∃ s M : ℕ, M + s = n ∧ 250 * s ≤ n ∧ n < 250 * s + 250 :=
    ⟨n / 250, n - n / 250, by omega, by omega, by omega⟩
  have hM1544 : 1544 ≤ M := by omega
  -- the invariant
  let P : Finset V → Prop := fun S => M ≤ #S ∧
    (100 : ℤ) + ((n : ℤ) - (#S : ℤ)) * (12 * (M : ℤ) - 100) ≤
      100 * (2 * E2 A S - (#S : ℤ) ^ 2)
  have hP0 : P univ := by
    refine ⟨by rw [Finset.card_univ, hn_def]; omega, ?_⟩
    rw [Finset.card_univ, hn_def]
    linarith
  -- delete low-degree vertices
  have descend : ∀ k : ℕ, ∀ S : Finset V, #S = M + k → P S →
      ∃ S', P S' ∧ (#S' = M ∨ (M < #S' ∧ ∀ v ∈ S', 47 * (#S' : ℤ) < 100 * dS A S' v)) := by
    intro k
    induction k with
    | zero =>
      intro S hS hPS
      exact ⟨S, hPS, Or.inl (by simpa using hS)⟩
    | succ k ih =>
      intro S hS hPS
      by_cases hlow : ∀ v ∈ S, 47 * (#S : ℤ) < 100 * dS A S v
      · exact ⟨S, hPS, Or.inr ⟨by omega, hlow⟩⟩
      · simp only [not_forall, not_lt] at hlow
        obtain ⟨v, hv, hle⟩ := hlow
        have hcard : #(S.erase v) = M + k := by
          rw [Finset.card_erase_of_mem hv]
          omega
        refine ih (S.erase v) hcard ⟨by omega, ?_⟩
        have h1 := hPS.2
        rw [E2_erase A hs hi hv, hcard]
        rw [hS] at h1 hle
        push_cast at h1 hle ⊢
        nlinarith
  obtain ⟨S, hPS, hcase⟩ := descend s univ (by rw [Finset.card_univ, hn_def]; omega) hP0
  have hcardle : #S ≤ n := hn_def ▸ Finset.card_le_univ S
  have hd_le : ∀ v, dS A S v ≤ dS A univ v := fun v => dS_mono A (Finset.subset_univ S) v
  have h12 : (0 : ℤ) ≤ 12 * (M : ℤ) - 100 := by omega
  have h1 := hPS.2
  rcases hcase with hSM | ⟨hlt, hhigh⟩
  · -- `s` vertices were deleted: the density theorem applies to `S`
    have h700 : (700 : ℤ) * n ≤ 703 * M := by
      have : 700 * n ≤ 703 * M := by omega
      exact_mod_cast this
    have hden := density_on A hs hi S (by
      intro a _ b _ c _ hab hac hbc
      have h2 := hcon' a b c hab hac hbc
      have ha := hd_le a
      have hb := hd_le b
      have hc := hd_le c
      rw [hSM]
      linarith)
    rw [hSM] at h1 hden
    have hnM : (n : ℤ) - (M : ℤ) = s := by
      have : (n : ℤ) = M + s := by exact_mod_cast hM.symm
      linarith
    rw [hnM] at h1
    have h2 : (M : ℤ) - 249 ≤ 250 * s := by omega
    have h4 := mul_le_mul_of_nonneg_right h2 h12
    have h5 : (0 : ℤ) ≤ ((M : ℤ) - 1544) * M := mul_nonneg (by omega) (by omega)
    nlinarith
  · -- the process stopped early: Mantel's theorem gives a triangle of large degree sum
    have hpos : (#S : ℤ) ^ 2 < 2 * E2 A S := by
      have : (0 : ℤ) ≤ ((n : ℤ) - (#S : ℤ)) * (12 * (M : ℤ) - 100) :=
        mul_nonneg (by omega) h12
      linarith
    by_cases hex : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, A a b = true ∧ A a c = true ∧ A b c = true
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hex
      have h2 := hcon' a b c hab hac hbc
      have ha1 := hhigh a ha
      have hb1 := hhigh b hb
      have hc1 := hhigh c hc
      have ha2 := hd_le a
      have hb2 := hd_le b
      have hc2 := hd_le c
      have hMS : (M : ℤ) < #S := by exact_mod_cast hlt
      have h140 : (140 : ℤ) * n ≤ 141 * M := by
        have : 140 * n ≤ 141 * M := by omega
        exact_mod_cast this
      linarith
    · have := mantel_on A hs S fun a ha b hb c hc h => hex ⟨a, ha, b, hb, c, hc, h⟩
      linarith

/-- The main theorem for a fixed `n ≥ 2000`. -/
theorem erdos_1033_lower_aux (n : ℕ) (hn : 2000 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hE : n ^ 2 < 4 * #G.edgeFinset) :
    ∃ t, G.IsNClique 3 t ∧ (7 / 5 : ℝ) * n ≤ ∑ v ∈ t, (G.degree v : ℝ) := by
  let A : Fin n → Fin n → Bool := fun u v => decide (G.Adj u v)
  have hs : ∀ u v, A u v = A v u := fun u v => decide_eq_decide.2 (G.adj_comm u v)
  have hi : ∀ u, A u u = false := fun u => by simp [A]
  have hdeg : ∀ v, dS A univ v = (G.degree v : ℤ) := by
    intro v
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
    simp [dS, A, bi]
  have hE2 : E2 A univ = 2 * (#G.edgeFinset : ℤ) := by
    unfold E2
    simp only [hdeg]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨a, b, c, hab, hac, hbc, hsum⟩ := exists_heavy_triangle A hs hi (by rw [hcard]; exact hn)
    (by
      rw [hcard, hE2]
      have : n ^ 2 < 2 * (2 * #G.edgeFinset) := by omega
      exact_mod_cast this)
  have hab' : G.Adj a b := of_decide_eq_true hab
  have hac' : G.Adj a c := of_decide_eq_true hac
  have hbc' : G.Adj b c := of_decide_eq_true hbc
  refine ⟨{a, b, c}, SimpleGraph.is3Clique_iff.2 ⟨a, b, c, hab', hac', hbc', rfl⟩, ?_⟩
  rw [Finset.sum_insert (by simp [hab'.ne, hac'.ne]), Finset.sum_insert (by simp [hbc'.ne]),
    Finset.sum_singleton]
  rw [hcard, hdeg, hdeg, hdeg] at hsum
  have h : (7 : ℝ) * n ≤ 5 * ((G.degree a : ℝ) + G.degree b + G.degree c) := by
    exact_mod_cast hsum
  linarith

end Erdos1033Lower
