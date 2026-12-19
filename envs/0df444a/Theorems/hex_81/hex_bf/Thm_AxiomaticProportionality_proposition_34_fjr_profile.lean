-- Prove2me | Theorems.hex_81.hex_bf.Thm_AxiomaticProportionality_proposition_34_fjr_profile
-- name    : AxiomaticProportionality.proposition_34_fjr_profile
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:05.867925+00:00
-- url     : https://prove2.me/theorems/81bfeaf8-7e7c-5f42-bd1c-a681cd562d40
-- title:
--   Proposition 34 — axiomatic profile of FJR (corrected: the no-witness clause concerns FJR, not the core)
-- statement:
--   FJR is witness-based and satisfies independence of losers, lower quota for party-lists and robustness to fully satisfied voters. Together with its natural witness, FJR satisfies individual discontentment. No witness function for FJR is cohesiveness-based, and none satisfies merge-proofness. FJR satisfies neither independence of approval swaps nor monotonicity.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
--   - reading: "its natural witness" (printed explicitly only for EJR+ and JR) → the explicit set of groups that the notion's definition forbids (wPJRPlus, wPJR, wEJR, wCore, wFJR, wFPJR, wSubCore, wDroopEJRPlus, wEqualEJRPlus, wOverlapPJR); reason: printed p. 14: "natural witness functions can be defined for all previously introduced proportionality notions" in the same way as w_EJR+
--   - reading: deviating groups N′ of the core, FJR and FPJR (no non-emptiness stated) → N′ non-empty; reason: the empty group is (β, ∅)-cohesive (and deviates with T = ∅ for the core), which would make every committee violate the notion; the cited sources and all of the paper's arguments use non-empty groups
--   - correction: "There does not exist any witness function for the core that is cohesiveness-based or satisfies merge-proofness" inside the proposition about FJR → ¬∃ w, CohesivenessBased FJR w and ¬∃ w, MergeProofness FJR w; reason: typo: the proof ("this instance also witnesses that FJR violates both cohesiveness-basedness and merge-proofness") and Table 2 concern FJR; the core claim is already Proposition 33. Excluded cases: none
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 34, printed p. 40 (PDF p. 41)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions

namespace AxiomaticProportionality

/-- **Proposition 34** (arXiv:2605.04612v1, printed p. 40, PDF p. 41), with "the core" in the
no-witness clause read as FJR (corrected). FJR is a witness-based proportionality notion satisfying
independence of losers, lower quota for party-lists and robustness to fully satisfied voters.
Together with its natural witness FJR satisfies individual discontentment. No witness function for
FJR is cohesiveness-based or satisfies merge-proofness. FJR does not satisfy independence of
approval swaps or monotonicity. -/
theorem proposition_34_fjr_profile :
    WitnessBased FJR ∧ IndependenceOfLosers FJR ∧ LowerQuota FJR ∧ RobustnessToFullySatisfied FJR ∧
      IndividualDiscontentment FJR wFJR ∧
      (¬∃ w : WitnessFn, CohesivenessBased FJR w) ∧ (¬∃ w : WitnessFn, MergeProofness FJR w) ∧
      ¬IndependenceOfApprovalSwaps FJR ∧ ¬Monotonicity FJR := by sorry

end AxiomaticProportionality
