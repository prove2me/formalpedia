-- Prove2me | Theorems.hex_ce.hex_c6.Thm_KDistinctLB_theorem_6_10
-- name    : KDistinctLB.theorem_6_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:17.355419+00:00
-- url     : https://prove2.me/theorems/cec67d3b-54a5-586f-9adc-9c951dcd47a7
-- title:
--   Theorem 6.10 — Element Distinctness search: success probability $O(1/n^2+T^3/n^2)$ when $q=\Omega(n^2)$
-- statement:
--   For every $c_q>0$ there is $C$ such that, whenever $q\ge c_qn^2$, every quantum algorithm solving the search version of Element Distinctness with $T$ queries has success probability
--   $$\le C\Bigl(\frac1{n^2}+\frac{T^3}{n^2}\Bigr)$$
--   on inputs with exactly one pair of equal elements, the partition into equal elements being uniform over all partitions with one pair and $n-2$ singletons and the string uniform among those agreeing to it (strict version); the algorithm must output the pair.
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - reading: success probability of an algorithm solving the search version → average-case success probability on the strict inputs, the partition drawn uniformly from the orbit of μ₀; reason: this is the distribution of the proof (Lemma 3.18, Proposition 4.4); average-case bounds imply worst-case bounds
--   - encoding: M = all partitions with one pair and n − 2 singletons → the orbit of any such μ₀; reason: the orbit is exactly this set
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 39, Theorem 6.10

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

universe u v w

namespace KDistinctLB

/-- **Theorem 6.10** (arXiv:2604.05133v2, p. 39). For every `c_q > 0` there is `C` such that, if
`q ≥ c_q n²`, any quantum algorithm solving the search version of Element Distinctness in `T`
queries (strict inputs with exactly one pair of equal elements, the pair's position uniformly
distributed — the orbit of any partition `μ₀` with one pair and `n − 2` singletons) has
average success probability at most `C (1/n² + T³/n²)`. -/
theorem theorem_6_10 :
    ∀ cq : ℝ, 0 < cq → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], cq * (n : ℝ) ^ 2 ≤ q →
      ∀ μ₀ : Setoid (Fin n), (∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1) →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (A : QueryAlg n q W (KSub n 2)) (T : ℕ),
        (kEqOrbitStrict (q := q) 2 μ₀).successProb A T ≤
          C * (1 / (n : ℝ) ^ 2 + (T : ℝ) ^ 3 / (n : ℝ) ^ 2) := by sorry

end KDistinctLB
