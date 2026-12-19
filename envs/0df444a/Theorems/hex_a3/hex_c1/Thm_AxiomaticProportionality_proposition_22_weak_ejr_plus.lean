-- Prove2me | Theorems.hex_a3.hex_c1.Thm_AxiomaticProportionality_proposition_22_weak_ejr_plus
-- name    : AxiomaticProportionality.proposition_22_weak_ejr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:10.463211+00:00
-- url     : https://prove2.me/theorems/a3c1c2ea-5599-5608-8c4d-0f8d826a193d
-- title:
--   Proposition 22 — weak-EJR+ fails only robustness to fully satisfied voters among the axioms of Theorem 4
-- statement:
--   Weak-EJR+ satisfies monotonicity, independence of losers, independence of approval swaps and lower quota (for party-lists). It does not satisfy robustness to fully satisfied voters. On some instance weak-EJR+ selects strictly more committees than EJR+.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: an instance in which the variant selects strictly more committees than EJR+ (PJR+) → ∃ I, EJRPlus I ⊂ X I (resp. PJRPlus I ⊂ X I); reason: EJR+ (PJR+) refines the variant on every instance, so "strictly more" is a proper superset
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 22, printed p. 29 (PDF p. 30)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

namespace AxiomaticProportionality

/-- **Proposition 22** (arXiv:2605.04612v1, printed p. 29, PDF p. 30). Weak-EJR+ satisfies
monotonicity, independence of losers, independence of approval swaps and lower quota. It does not
satisfy robustness to fully satisfied voters. There is an instance in which weak-EJR+ selects
strictly more committees than EJR+. -/
theorem proposition_22_weak_ejr_plus :
    Monotonicity WeakEJRPlus ∧ IndependenceOfLosers WeakEJRPlus ∧
      IndependenceOfApprovalSwaps WeakEJRPlus ∧ LowerQuota WeakEJRPlus ∧
      ¬RobustnessToFullySatisfied WeakEJRPlus ∧ ∃ I : Instance, EJRPlus I ⊂ WeakEJRPlus I := by sorry

end AxiomaticProportionality
