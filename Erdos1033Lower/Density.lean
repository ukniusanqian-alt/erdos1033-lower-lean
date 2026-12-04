module

public import Erdos1033Lower.CertCheck

/-!
# Erdős 1033, lower bound: the density theorem

`density`: let `A` be the (symmetric, irreflexive) boolean adjacency matrix of a graph on a finite
type `V` with `m` vertices. If every triangle `a b c` has `deg a + deg b + deg c ≤ (703/500) m`,
then `∑ v, deg v ≤ (2501/5000) m²`, i.e. the graph has at most `(1/4 + 1/10000) m²` edges.

Proof. Sum the weight `W` of the pulled-back labelled graph over **all** maps `φ : Fin 5 → V`
(injective or not: a non-injective `φ` still pulls back to a graph on five labelled vertices).

* Relabelling `φ` by a permutation of `Fin 5` permutes the maps, so the sum of `W` equals `1/120` of
  the sum of the symmetrised weight, which is `≤ 0` pointwise by the certificate (`cert_check`).
* Written as a five-fold sum over `a b c d e : V`, the sum of `W` splits into four parts:
  the edge part `2^88 m³ (5000 ∑ deg - 2501 m²)`; two sum-of-squares parts, each `≥ 0` because the
  tables are Gram matrices; and the multiplier part, `≥ 0` because for a triangle `a b c` the sum
  over `e` of `703 - 500 #{neighbours of e among a b c}` is
  `703 m - 500 (deg a + deg b + deg c) ≥ 0`.

No error term appears, so the statement is exact for every `m`.
-/

open Finset

@[expose] public noncomputable section

namespace Erdos1033Lower

variable {V : Type*} [Fintype V]

/-- The degree of `v` for a boolean adjacency matrix. -/
def deg (A : V → V → Bool) (v : V) : ℤ := ∑ w, bi (A v w)

/-- The labelled graph on `Fin 5` pulled back along `φ`. -/
def pat (A : V → V → Bool) (φ : Fin 5 → V) : Fin 5 → Fin 5 → Bool := fun i j => A (φ i) (φ j)

theorem bi_nonneg (b : Bool) : 0 ≤ bi b := by cases b <;> decide

theorem K88_pos : 0 < K88 := by decide

theorem KL_nonneg : 0 ≤ KL := by decide

/-! ### Sums over maps `Fin 5 → V` -/

theorem sum_comp_perm (F : (Fin 5 → V) → ℤ) (π : Fin 5 → Fin 5) (hπ : Function.Bijective π) :
    ∑ φ : Fin 5 → V, F (φ ∘ π) = ∑ φ : Fin 5 → V, F φ :=
  Equiv.sum_comp ((Equiv.ofBijective π hπ).symm.arrowCongr (Equiv.refl V)) F

theorem sum_fin_succ {n : ℕ} (F : (Fin (n + 1) → V) → ℤ) :
    ∑ φ, F φ = ∑ a, ∑ ψ : Fin n → V, F (Matrix.vecCons a ψ) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => V)).sum_comp F, Fintype.sum_prod_type]
  rfl

theorem sum_fin_zero (F : (Fin 0 → V) → ℤ) : ∑ φ, F φ = F ![] := by
  rw [Fintype.sum_unique]
  congr 1

theorem sum_fin5 (F : (Fin 5 → V) → ℤ) :
    ∑ φ, F φ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F ![a, b, c, d, e] := by
  simp only [sum_fin_succ, sum_fin_zero]

/-! ### Symmetrisation -/

theorem sum_W_nonpos (A : V → V → Bool) (hs : ∀ u v, A u v = A v u) (hi : ∀ u, A u u = false) :
    ∑ φ : Fin 5 → V, W (pat A φ) ≤ 0 := by
  have key : ∀ l : List P5, (∀ p ∈ l, Function.Bijective p.app) →
      ∑ φ : Fin 5 → V, (l.map fun p => W fun i j => pat A φ (p.app i) (p.app j)).sum =
        l.length * ∑ φ : Fin 5 → V, W (pat A φ) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
      have h1 := sum_comp_perm (fun φ => W (pat A φ)) p.app (h p List.mem_cons_self)
      have h2 : ∑ φ : Fin 5 → V, W (fun i j => pat A φ (p.app i) (p.app j)) =
          ∑ φ : Fin 5 → V, W (pat A φ) := h1
      rw [h2]
      push_cast
      ring
  have h1 : ∑ φ : Fin 5 → V, symSum (pat A φ) ≤ 0 :=
    Finset.sum_nonpos fun φ _ => cert_check _ (fun i j => hs _ _) (fun i => hi _)
  have h2 := key plist plist_bijective
  rw [plist_length] at h2
  have h3 : ∑ φ : Fin 5 → V, symSum (pat A φ) = (120 : ℕ) * ∑ φ : Fin 5 → V, W (pat A φ) := h2
  rw [h3] at h1
  push_cast at h1
  linarith

/-! ### The four parts -/

theorem sum_mul_self_nonneg {ι : Type*} [Fintype ι] (f : ι → ℤ) : 0 ≤ ∑ x, ∑ y, f x * f y := by
  rw [← Finset.sum_mul_sum]
  exact mul_self_nonneg _

theorem sum_dot8_nonneg {ι : Type*} [Fintype ι] (v : ι → Vec8) :
    0 ≤ ∑ x, ∑ y, dot8 (v x) (v y) := by
  simp only [dot8, Finset.sum_add_distrib]
  have h0 := sum_mul_self_nonneg fun x => (v x).c0
  have h1 := sum_mul_self_nonneg fun x => (v x).c1
  have h2 := sum_mul_self_nonneg fun x => (v x).c2
  have h3 := sum_mul_self_nonneg fun x => (v x).c3
  have h4 := sum_mul_self_nonneg fun x => (v x).c4
  have h5 := sum_mul_self_nonneg fun x => (v x).c5
  have h6 := sum_mul_self_nonneg fun x => (v x).c6
  have h7 := sum_mul_self_nonneg fun x => (v x).c7
  linarith

theorem part_E (A : V → V → Bool) :
    ∑ a : V, ∑ b : V, ∑ _c : V, ∑ _d : V, ∑ _e : V, K88 * (5000 * bi (A a b) - 2501) =
      K88 * (Fintype.card V : ℤ) ^ 3 *
        (5000 * ∑ a, deg A a - 2501 * (Fintype.card V : ℤ) ^ 2) := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, deg, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

theorem part_S3 (A : V → V → Bool) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      5000 * Q3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  simp only [← Finset.mul_sum, Q3_eq]
  exact mul_nonneg (by norm_num)
    (sum_dot8_nonneg fun d => L3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d))

theorem part_S1 (A : V → V → Bool) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      5000 * Q1 (A a b) (A a c) (A b c) (A a d) (A a e) (A d e) := by
  refine Finset.sum_nonneg fun a _ => ?_
  have h := sum_dot8_nonneg fun x : V × V => L1 (A a x.1) (A a x.2) (A x.1 x.2)
  simp only [Fintype.sum_prod_type] at h
  simp only [← Finset.mul_sum, Q1_eq]
  exact mul_nonneg (by norm_num) h

theorem part_L (A : V → V → Bool)
    (hT : ∀ a b c, A a b = true → A a c = true → A b c = true →
      500 * (deg A a + deg A b + deg A c) ≤ 703 * (Fintype.card V : ℤ)) :
    0 ≤ ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V,
      cond (A a b && A a c && A b c)
        (KL * lam (A a d) (A b d) (A c d) * (703 - 500 * (bi (A a e) + bi (A b e) + bi (A c e))))
        0 := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  cases h : (A a b && A a c && A b c)
  · simp
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hab, hac⟩, hbc⟩ := h
    have hsum : ∑ e : V, (703 - 500 * (bi (A a e) + bi (A b e) + bi (A c e))) =
        703 * (Fintype.card V : ℤ) - 500 * (deg A a + deg A b + deg A c) := by
      simp only [deg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    simp only [Bool.cond_true, ← Finset.mul_sum, hsum]
    refine Finset.sum_nonneg fun d _ => mul_nonneg (mul_nonneg KL_nonneg (lam_nonneg _ _ _)) ?_
    linarith [hT a b c hab hac hbc]

/-! ### The density theorem -/

/-- **Density theorem.** If every triangle has degree sum at most `(703/500) m`, then the sum of
all degrees (twice the number of edges) is at most `(2501/5000) m²`. -/
theorem density (A : V → V → Bool) (hs : ∀ u v, A u v = A v u) (hi : ∀ u, A u u = false)
    (hT : ∀ a b c, A a b = true → A a c = true → A b c = true →
      500 * (deg A a + deg A b + deg A c) ≤ 703 * (Fintype.card V : ℤ)) :
    5000 * ∑ a, deg A a ≤ 2501 * (Fintype.card V : ℤ) ^ 2 := by
  have h0 := sum_W_nonpos A hs hi
  rw [sum_fin5] at h0
  have h1 : ∀ a b c d e : V, W (pat A ![a, b, c, d, e]) =
      K88 * (5000 * bi (A a b) - 2501) +
        5000 * Q3 (A a b) (A a c) (A b c) (A a d) (A b d) (A c d) (A a e) (A b e) (A c e) +
        5000 * Q1 (A a b) (A a c) (A b c) (A a d) (A a e) (A d e) +
        cond (A a b && A a c && A b c)
          (KL * lam (A a d) (A b d) (A c d) *
            (703 - 500 * (bi (A a e) + bi (A b e) + bi (A c e)))) 0 :=
    fun _ _ _ _ _ => rfl
  simp only [h1, Finset.sum_add_distrib] at h0
  rw [part_E] at h0
  have h3 := part_S3 A
  have h4 := part_S1 A
  have h5 := part_L A hT
  have h6 : K88 * (Fintype.card V : ℤ) ^ 3 *
      (5000 * ∑ a, deg A a - 2501 * (Fintype.card V : ℤ) ^ 2) ≤ 0 := by linarith
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hm | hm
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hm
    simp
  · have hpos : 0 < K88 * (Fintype.card V : ℤ) ^ 3 := by
      have : (0 : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast hm
      have := K88_pos
      positivity
    have := nonpos_of_mul_nonpos_right h6 hpos
    linarith

end Erdos1033Lower
