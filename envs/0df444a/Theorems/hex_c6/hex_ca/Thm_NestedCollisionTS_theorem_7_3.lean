-- Prove2me | Theorems.hex_c6.hex_ca.Thm_NestedCollisionTS_theorem_7_3
-- name    : NestedCollisionTS.theorem_7_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:44.801932+00:00
-- url     : https://prove2.me/theorems/c6cae639-bf5f-540b-9061-6a553b7ea47e
-- title:
--   Theorem 7.3 — classical: outputting K same-sum ℓ-tuples has probability O(T^ℓ/(K^{1/ℓ}N))^{K^{1/ℓ}}
-- statement:
--   **Theorem 7.3** (arXiv:2602.23763v3, p. 30). Under the hypotheses of Theorem 7.1, the probability that a classical algorithm with $T=\Omega(K)$ queries outputs $K$ distinct $\ell$-tuples with the same sum is at most $O\big(T^\ell/(K^{1/\ell}N)\big)^{K^{1/\ell}}$.
--
--   Lean: the constants are read as in Theorem 7.1. The output is a set of tuples, and the event is that some $y$ is the sum of at least $K$ valid output tuples.
--
--   Differences from the source:
--   - encoding: "M sufficiently large polynomial in N", "K = Ω(log N)^ℓ", "T = Ω(K)" and the O of the bound → ∀ c_K c_T c_M, ∃ C a N_*: N^a ≤ M ≤ N^{c_M}, K ≥ c_K (log N)^ℓ, T ≥ c_T K; the constant C inside the power; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1)
--   - reading: "distinct ℓ-tuples" (Sections 7-9) → valid tuples x₁ < ⋯ < x_ℓ (Definition 6.1), i.e. ℓ-subsets; reason: Lemma 6.3 counts (T choose ℓ) tuples of queried points; Definition 6.1 calls these valid tuples
--   - encoding: classical algorithm with T queries that outputs tuples → a randomized adaptive query strategy making T queries and outputting a set of tuples (a function of the seed and of the answers); reason: an unbounded classical algorithm is a distribution over deterministic decision trees
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 7.3, p. 30

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 7.3** (arXiv:2602.23763v3, p. 30). Let `H : [M] → [N]` be a random oracle with
sufficiently large polynomial `M` in `N` and let `K = Ω(log N)^ℓ`. For any classical algorithm with
`T = Ω(K)` oracle queries, the probability that it outputs `K` distinct `ℓ`-tuples with the same
sum is at most `O(T^ℓ / (K^{1/ℓ} N))^{K^{1/ℓ}}`.

Reading as in Theorem 7.1; the output is a set of `ℓ`-tuples and the event is that some `y` is the
sum of at least `K` valid output tuples. -/
theorem theorem_7_3 (l : ℕ) (hl : 1 ≤ l) (cK cT cM : ℝ) (hcK : 0 < cK) (hcT : 0 < cT)
    (hcM : 0 < cM) :
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℝ, ∃ Nstar : ℕ, ∀ (N M K T : ℕ) [NeZero N], Nstar ≤ N →
      (N : ℝ) ^ a ≤ M → (M : ℝ) ≤ (N : ℝ) ^ cM →
      cK * Real.log N ^ l ≤ K → cT * K ≤ T →
      ∀ A : HQueryAlg M N l T,
        avg (fun H : Fin M → Fin N => ∑ ω, A.μ ω *
          (if ∃ y : Fin N, K ≤ countSumIn H (A.out ω (A.answers H ω)) y then 1 else 0)) ≤
          (C * (T : ℝ) ^ l / ((K : ℝ) ^ ((1 : ℝ) / l) * N)) ^ ((K : ℝ) ^ ((1 : ℝ) / l)) := by sorry

end NestedCollisionTS
