-- Prove2me | Theorems.hex_9f.hex_f9.Thm_AxiomaticProportionality_proposition_23_difference_ejr_plus
-- name    : AxiomaticProportionality.proposition_23_difference_ejr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:47.204609+00:00
-- url     : https://prove2.me/theorems/9ff92baa-3536-54cc-ba9d-d3bb049d53cb
-- title:
--   Proposition 23 — difference-EJR+ fails only independence of losers among the axioms of Theorem 4 (corrected: Definition 21 with the EJR-style count)
-- statement:
--   Here difference-EJR+ forbids an $\ell$-large group $N'\subseteq N_c$ ($c\notin W$) whose members have equal $A_i\setminus W$ and all satisfy $|A_i\cap W|<\ell$. Difference-EJR+ satisfies monotonicity, robustness to fully satisfied voters, independence of approval swaps and lower quota (for party-lists). It does not satisfy independence of losers. On some instance difference-EJR+ selects strictly more committees than EJR+.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: an instance in which the variant selects strictly more committees than EJR+ (PJR+) → ∃ I, EJRPlus I ⊂ X I (resp. PJRPlus I ⊂ X I); reason: EJR+ (PJR+) refines the variant on every instance, so "strictly more" is a proper superset
--   - correction: Definition 21 (difference-EJR+) printed with the union count |⋃_{i∈N′} A_i ∩ W| < ℓ (identical to Definition 24); with it the independence-of-approval-swaps clause of Proposition 23 is false → DifferenceEJRPlusCond uses the EJR-style count |A_i ∩ W| < ℓ for all i ∈ N′; reason: counterexample to the printed text: k = 2, W = {w1, w2}, A_1 = {w1, c}, A_2 = {w2, c}; W satisfies the printed condition, but the swap A′_2 = {w1, c} creates the violating group {1, 2} with ℓ = 2 (proved in Solutions/verification, printed_def21_not_swaps). The EJR-style count follows the pattern of Definitions 19–20 and the name "EJR+", and makes every clause true (Figure 9 still separates IL and EJR+). Excluded cases: none
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 23, printed p. 29 (PDF p. 30)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

namespace AxiomaticProportionality

/-- **Proposition 23** (arXiv:2605.04612v1, printed p. 29, PDF p. 30), for difference-EJR+ with the
EJR-style count (Definition 21 corrected). Difference-EJR+ satisfies monotonicity, robustness to
fully satisfied voters, independence of approval swaps and lower quota. It does not satisfy
independence of losers. There is an instance in which difference-EJR+ selects strictly more
committees than EJR+. -/
theorem proposition_23_difference_ejr_plus :
    Monotonicity DifferenceEJRPlus ∧ RobustnessToFullySatisfied DifferenceEJRPlus ∧
      IndependenceOfApprovalSwaps DifferenceEJRPlus ∧ LowerQuota DifferenceEJRPlus ∧
      ¬IndependenceOfLosers DifferenceEJRPlus ∧
      ∃ I : Instance, EJRPlus I ⊂ DifferenceEJRPlus I := by sorry

end AxiomaticProportionality
