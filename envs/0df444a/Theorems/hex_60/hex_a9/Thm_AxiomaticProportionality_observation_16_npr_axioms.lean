-- Prove2me | Theorems.hex_60.hex_a9.Thm_AxiomaticProportionality_observation_16_npr_axioms
-- name    : AxiomaticProportionality.observation_16_npr_axioms
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:06.908423+00:00
-- url     : https://prove2.me/theorems/60a97ae0-8030-5f72-a81a-1433d80f3bf9
-- title:
--   Observation 16 — NPR satisfies the five axioms of Theorem 4 and NPR ⊊ EJR+
-- statement:
--   NPR satisfies independence of losers, monotonicity, robustness to fully satisfied voters, independence of approval swaps and lower quota for party-lists. Further, $\mathrm{NPR}\subsetneq\mathrm{EJR+}$: NPR refines EJR+, and on some instance they select different committees.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: NPR ⊊ EJR+ → Refines NPR EJRPlus ∧ ∃ I, NPR I ≠ EJRPlus I; reason: strict refinement of notions means refinement and inequality
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Observation 16, printed p. 25 (PDF p. 26)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

namespace AxiomaticProportionality

/-- **Observation 16** (arXiv:2605.04612v1, printed p. 25, PDF p. 26). NPR satisfies independence of
losers, monotonicity, robustness to fully satisfied voters, independence of approval swaps and
lower quota for party-lists. Further, `NPR ⊊ EJR+`: `NPR ⊆ EJR+` and `NPR ≠ EJR+`. -/
theorem observation_16_npr_axioms :
    IndependenceOfLosers NPR ∧ Monotonicity NPR ∧ RobustnessToFullySatisfied NPR ∧
      IndependenceOfApprovalSwaps NPR ∧ LowerQuota NPR ∧ Refines NPR EJRPlus ∧
      ∃ I : Instance, NPR I ≠ EJRPlus I := by sorry

end AxiomaticProportionality
