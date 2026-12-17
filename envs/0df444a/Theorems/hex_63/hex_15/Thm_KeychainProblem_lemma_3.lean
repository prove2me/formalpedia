-- Prove2me | Theorems.hex_63.hex_15.Thm_KeychainProblem_lemma_3
-- name    : KeychainProblem.lemma_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:20.205122+00:00
-- url     : https://prove2.me/theorems/63155e97-8780-50e8-a634-e25dd4d19cde
-- title:
--   Lemma 3 — Algorithm 1 finds at most k disjoint maximum-weight antichains in polynomial time (corrected: Algorithm 1, not Protocol 1)
-- statement:
--   Algorithm 1 computes at most $k$ disjoint antichains with maximum total vertex weight in polynomial time. On every forest with rational vertex weights and every $k\ge1$:
--   - its output $A_1,\dots,A_k$ consists of pairwise disjoint antichains of the forest;
--   - the weight of their union is at least that of the union of any $k$ antichains;
--   - the map from input to output is computable in polynomial time.
--
--   Differences from the source:
--   - correction: Protocol 1 computes … → Algorithm 1 computes …; reason: typo: the lemma is stated right after Algorithm 1 (p. 37) and its proof analyses the recursion of Algorithm 1; Protocol 1 (p. 9) is the interaction protocol and computes nothing
--   - reading: backtrack to recover antichains A_1, …, A_k (tie-breaking and the combination of the trees of a forest unspecified) → ties are broken towards excluding the node; the program is run from every root and the results combined; reason: any consistent choice realizes the printed backtracking
--   - reading: time O(k·|V|) / polynomial time → bit-model polynomial time with N and k in unary and rational weights; reason: one computational model for the mission
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Lemma 3, p. 37

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_13.hex_d0.Def_KeychainProblem_Algorithm1

namespace KeychainProblem

/-- **Lemma 3** (Disjoint Antichain Algorithm) (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu,
The Keychain Problem, arXiv:2509.06187v2, Lemma 3, p. 37). Algorithm 1 computes at most `k`
disjoint antichains with maximum total vertex weight in polynomial time: on every forest with
rational vertex weights and every `k ≥ 1`, its output `A_1, …, A_k` consists of pairwise
disjoint antichains of the forest whose union has weight at least that of the union of any `k`
antichains, and the map from the input to this output is computable in polynomial time.

**Formalization Note.** The printed statement says "Protocol 1"; the protocol meant is
Algorithm 1 of the same page (Protocol 1 is the interaction protocol of p. 9). Algorithm 1 is
`alg1Antichains` (the DP `alg1Opt`, backtracking `alg1Back`, run from every root). Weights of
any sign; `k` in unary in the input code. -/
theorem lemma_3 :
    ∃ F : List Bool → List Bool, PolyTime F ∧
      ∀ (N : ℕ) (par : Fin N → Option (Fin N)) (w : Fin N → ℚ) (k : ℕ),
        IsForest par → 0 < k →
          F (alg1InputCode par w k).enc = (setFamilyCode (alg1Antichains par w k)).enc ∧
          (∀ l, IsForestAntichain par (alg1Antichains par w k l)) ∧
          (∀ l l', l ≠ l' → Disjoint (alg1Antichains par w k l) (alg1Antichains par w k l')) ∧
          ∀ B : Fin k → Finset (Fin N), (∀ l, IsForestAntichain par (B l)) →
            ∑ i ∈ Finset.univ.biUnion B, w i ≤
              ∑ i ∈ Finset.univ.biUnion (alg1Antichains par w k), w i := by sorry

end KeychainProblem
