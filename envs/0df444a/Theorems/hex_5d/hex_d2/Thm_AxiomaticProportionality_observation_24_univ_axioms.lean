-- Prove2me | Theorems.hex_5d.hex_d2.Thm_AxiomaticProportionality_observation_24_univ_axioms
-- name    : AxiomaticProportionality.observation_24_univ_axioms
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:40.558027+00:00
-- url     : https://prove2.me/theorems/5dd238c7-2d3a-58f9-bbfb-a5fe430b4c72
-- title:
--   Observation 24 — univ satisfies all axioms of Theorem 4 except lower quota
-- statement:
--   The universal notion univ satisfies monotonicity, robustness to fully satisfied voters, independence of approval swaps and independence of losers. It does not satisfy lower quota for party-lists.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Observation 24, printed p. 30 (PDF p. 31)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms

namespace AxiomaticProportionality

/-- **Observation 24** (arXiv:2605.04612v1, printed p. 30, PDF p. 31). The universal notion `univ`
satisfies monotonicity, robustness to fully satisfied voters, independence of approval swaps and
independence of losers, but not lower quota for party-lists. -/
theorem observation_24_univ_axioms :
    Monotonicity univNotion ∧ RobustnessToFullySatisfied univNotion ∧
      IndependenceOfApprovalSwaps univNotion ∧ IndependenceOfLosers univNotion ∧
      ¬LowerQuota univNotion := by sorry

end AxiomaticProportionality
