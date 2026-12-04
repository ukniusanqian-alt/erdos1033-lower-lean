module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Challenge: a lower bound of `7/5` for Erdős Problem 1033

Let `h(n)` be the largest number such that every graph on `n` vertices with more than `n² / 4`
edges contains a triangle whose vertices have degrees summing to at least `h(n)`. This is a problem
of Bollobás and Erdős, see https://www.erdosproblems.com/1033. Fan (*Degree sum for a triangle in a
graph*, J. Graph Theory 12 (1988), 249–263) proved `h(n) ≥ (21/16) n`.

The statement below says `h(n) ≥ (7/5) n` for every `n ≥ 2000`. It has the shape of
`Erdos1033.erdos_1033.variants.fan` of google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/1033.lean`), with `21 * n ≤ 16 * _` replaced by `7 * n ≤ 5 * _`
and the extra hypothesis `2000 ≤ n`. This file imports only Mathlib.
-/

@[expose] public section

namespace Erdos1033

/-- For every `n ≥ 2000`, every graph on `n` vertices with more than `n² / 4` edges contains a
triangle whose vertex degrees sum to at least `(7/5) n`. -/
theorem erdos_1033.variants.seven_fifths (n : ℕ) (hn : 2000 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : n ^ 2 < 4 * G.edgeFinset.card) :
    ∃ t, G.IsNClique 3 t ∧ 7 * n ≤ 5 * ∑ v ∈ t, G.degree v := by
  sorry

end Erdos1033
