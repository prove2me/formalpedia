-- Prove2me | Theorems.hex_b1.hex_5b.Thm_AxiomaticProportionality_proposition_38_sub_core_profile
-- name    : AxiomaticProportionality.proposition_38_sub_core_profile
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:10.793083+00:00
-- url     : https://prove2.me/theorems/b15be8fa-6757-528a-a078-2064119356ce
-- title:
--   Proposition 38 — axiomatic profile of the sub-core
-- statement:
--   The sub-core is witness-based, satisfies independence of losers, monotonicity and robustness to fully satisfied voters, and is a lower quota extension. Together with its natural witness, the sub-core satisfies individual discontentment and merge-proofness. The sub-core does not satisfy independence of approval swaps, and it has no cohesiveness-based witness function.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
--   - reading: "its natural witness" (printed explicitly only for EJR+ and JR) → the explicit set of groups that the notion's definition forbids (wPJRPlus, wPJR, wEJR, wCore, wFJR, wFPJR, wSubCore, wDroopEJRPlus, wEqualEJRPlus, wOverlapPJR); reason: printed p. 14: "natural witness functions can be defined for all previously introduced proportionality notions" in the same way as w_EJR+
--   - reading: A_i ∩ C′ ⊃ A_i ∩ W (Definition 30) → strict superset ⊂; reason: the brief and the proof of Proposition 36 use a proper superset; with ⊇ the whole electorate (k-large) would deviate with C′ = ⋃_i (A_i ∩ W) ⊆ W of size at most k, so no committee would be in the sub-core
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 38, printed p. 42 (PDF p. 43)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions

namespace AxiomaticProportionality

/-- **Proposition 38** (arXiv:2605.04612v1, printed p. 42, PDF p. 43). The sub-core is a
witness-based proportionality notion satisfying independence of losers, monotonicity and robustness
to fully satisfied voters, and is a lower quota extension. Together with its natural witness the
sub-core satisfies individual discontentment and merge-proofness. The sub-core does not satisfy
independence of approval swaps, and there is no cohesiveness-based witness function for it. -/
theorem proposition_38_sub_core_profile :
    WitnessBased SubCore ∧ IndependenceOfLosers SubCore ∧ Monotonicity SubCore ∧
      RobustnessToFullySatisfied SubCore ∧ LowerQuotaExtension SubCore ∧
      IndividualDiscontentment SubCore wSubCore ∧ MergeProofness SubCore wSubCore ∧
      ¬IndependenceOfApprovalSwaps SubCore ∧ ¬∃ w : WitnessFn, CohesivenessBased SubCore w := by sorry

end AxiomaticProportionality
