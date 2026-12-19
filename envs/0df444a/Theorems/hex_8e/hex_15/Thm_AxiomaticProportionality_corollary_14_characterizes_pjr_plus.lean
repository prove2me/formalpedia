-- Prove2me | Theorems.hex_8e.hex_15.Thm_AxiomaticProportionality_corollary_14_characterizes_pjr_plus
-- name    : AxiomaticProportionality.corollary_14_characterizes_pjr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:18.923676+00:00
-- url     : https://prove2.me/theorems/8e15acef-da45-53a8-86d8-ae63e013633a
-- title:
--   Corollary 14 — characterization of PJR+ among witness-based notions
-- statement:
--   Let $f$ be a lower quota extension satisfying monotonicity, and $w$ a witness function of $f$ such that $(f,w)$ is cohesiveness-based and satisfies merge-proofness. Then $f=\mathrm{PJR+}$.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
--   - encoding: f = EJR+ / f = PJR+ (equality of proportionality notions) → ∀ I, f I = EJRPlus I (resp. PJRPlus I); reason: equality of notions is equality of the selected sets on every instance
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Corollary 14, printed p. 17 (PDF p. 18)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

namespace AxiomaticProportionality

/-- **Corollary 14** (arXiv:2605.04612v1, printed p. 17, PDF p. 18). Let `f` be a lower quota
extension satisfying monotonicity and `w` a witness function of `f` such that `(f, w)` is
cohesiveness-based and satisfies merge-proofness. Then `f = PJR+`. -/
theorem corollary_14_characterizes_pjr_plus (f : ProportionalityNotion) (w : WitnessFn)
    (hf : LowerQuotaExtension f) (hm : Monotonicity f) (hc : CohesivenessBased f w)
    (hp : MergeProofness f w) : ∀ I : Instance, f I = PJRPlus I := by sorry

end AxiomaticProportionality
