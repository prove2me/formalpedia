-- Prove2me | Theorems.hex_4a.hex_06.Thm_AxiomaticProportionality_proposition_27_difference_pjr_plus
-- name    : AxiomaticProportionality.proposition_27_difference_pjr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:13.496174+00:00
-- url     : https://prove2.me/theorems/4a06a684-72c3-54a4-a025-32424f1132d1
-- title:
--   Proposition 27 — difference-PJR+ fails only independence of losers among the axioms of Theorem 2
-- statement:
--   Difference-PJR+ satisfies monotonicity, robustness to fully satisfied voters and lower quota (for party-lists). It does not satisfy independence of losers. On some instance difference-PJR+ selects strictly more committees than PJR+.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: an instance in which the variant selects strictly more committees than EJR+ (PJR+) → ∃ I, EJRPlus I ⊂ X I (resp. PJRPlus I ⊂ X I); reason: EJR+ (PJR+) refines the variant on every instance, so "strictly more" is a proper superset
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 27, printed p. 32 (PDF p. 33)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

namespace AxiomaticProportionality

/-- **Proposition 27** (arXiv:2605.04612v1, printed p. 32, PDF p. 33). Difference-PJR+ satisfies
monotonicity, robustness to fully satisfied voters and lower quota. It does not satisfy independence
of losers. There is an instance in which difference-PJR+ selects strictly more committees than
PJR+. -/
theorem proposition_27_difference_pjr_plus :
    Monotonicity DifferencePJRPlus ∧ RobustnessToFullySatisfied DifferencePJRPlus ∧
      LowerQuota DifferencePJRPlus ∧ ¬IndependenceOfLosers DifferencePJRPlus ∧
      ∃ I : Instance, PJRPlus I ⊂ DifferencePJRPlus I := by sorry

end AxiomaticProportionality
