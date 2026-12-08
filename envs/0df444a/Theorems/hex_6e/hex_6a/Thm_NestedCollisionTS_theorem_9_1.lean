-- Prove2me | Theorems.hex_6e.hex_6a.Thm_NestedCollisionTS_theorem_9_1
-- name    : NestedCollisionTS.theorem_9_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:43.795132+00:00
-- url     : https://prove2.me/theorems/6e6a2acd-0a67-5376-8447-d3e885890b1e
-- title:
--   Theorem 9.1 — classical time-space bound: the expected number of same-sum ℓ-tuples found is O(S^{(ℓ²−1)/ℓ} T / N^{1/ℓ}) (FLIP model)
-- statement:
--   **Theorem 9.1** (arXiv:2602.23763v3, p. 52). Let $H:[M]\to[N]$ be a random oracle with $M$ a sufficiently large polynomial of $N$, and let $\ell\ge2$. Consider a classical algorithm with space $S$ and $T$ queries to $H$ or $\mathsf{FLIP}$, where $S=\Omega(\log N)$ and $S=O(N^{1/(\ell^2-1)})$. The expected maximum number of $\ell$-tuples with the same sum that it finds is $O(S^{(\ell^2-1)/\ell}T/N^{1/\ell})$.
--
--   Lean: $c_{lo},c_{hi},c_M>0$ are fixed first, then $C$, $a$ and $N_*$. `FlipAlg` is the FLIP model, the expectation is over uniform $H$, $g$ and the randomness, and the number found is read from the final write-only memory.
--
--   Differences from the source:
--   - encoding: "S = Ω(log N)", "S = O(N^{1/(ℓ²-1)})", "M sufficiently large polynomial" and the O → ∀ c_lo c_hi c_M, ∃ C a N_*: c_lo log N ≤ S ≤ c_hi N^{1/(ℓ²-1)}, N^a ≤ M ≤ N^{c_M}; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1)
--   - reading: classical algorithm with space S (the paper does not define the model) → at most 2^S states between steps, randomized computationally unbounded transitions, each query reads its address from the state and stores the answer in the state; output decoded from the final state; reason: standard branching-program model (BRIEF standing assumption 5)
--   - reading: "distinct ℓ-tuples" (Sections 7-9) → valid tuples x₁ < ⋯ < x_ℓ (Definition 6.1), i.e. ℓ-subsets; reason: Lemma 6.3 counts (T choose ℓ) tuples of queried points; Definition 6.1 calls these valid tuples
--   - reading: "the expectation of the maximum number of ℓ-tuples with the same sum found"; FLIP returns "a random generated value g(x₁,…,x_ℓ)" → E[foundSameSum] with foundSameSum = the number of valid tuples with memory bit 1 if they all share an H-sum, else 0 (the largest K such that the algorithm "finds K tuples with the same sum", p. 52); g uniform with values in [N₀], N₀ arbitrary; reason: the paper's definition of finding K tuples with the same sum (p. 52); the range of g is not specified
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 9.1, p. 52

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 9.1** (arXiv:2602.23763v3, p. 52). Let `H : [M] → [N]` be a random oracle with
sufficiently large `M` polynomial in `N`. For `ℓ ≥ 2` and for any classical algorithm with space
`S` and `T` oracle queries on either `H` or `FLIP`, the expectation of the maximum number of
`ℓ`-tuples with the same sum found by the algorithm is `O(S^{(ℓ²-1)/ℓ} T / N^{1/ℓ})` if
`S = Ω(log N)` and `S = O(N^{1/(ℓ²-1)})`.

Reading: `c_lo, c_hi, c_M > 0` fixed first, then `C`, `a`, `N_*`; `N^a ≤ M ≤ N^{c_M}`; the values
`g(x₁, …, x_ℓ) ∈ [N₀]` returned by `FLIP` are uniformly random (lazily sampled), `N₀` arbitrary;
the number found is read from the final write-only memory (`foundSameSum`). -/
theorem theorem_9_1 (l : ℕ) (hl : 2 ≤ l) (clo chi cM : ℝ) (hclo : 0 < clo) (hchi : 0 < chi)
    (hcM : 0 < cM) :
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℝ, ∃ Nstar : ℕ, ∀ (N N0 M : ℕ) [NeZero N], Nstar ≤ N →
      (N : ℝ) ^ a ≤ M → (M : ℝ) ≤ (N : ℝ) ^ cM →
      ∀ S T : ℕ, clo * Real.log N ≤ S → (S : ℝ) ≤ chi * (N : ℝ) ^ ((1 : ℝ) / ((l : ℝ) ^ 2 - 1)) →
      ∀ A : FlipAlg M N l N0, Fintype.card A.σ ≤ 2 ^ S → cNumQ A.prog ≤ T →
        A.expectedFound ≤
          C * (S : ℝ) ^ (((l : ℝ) ^ 2 - 1) / l) * T / (N : ℝ) ^ ((1 : ℝ) / l) := by sorry

end NestedCollisionTS
