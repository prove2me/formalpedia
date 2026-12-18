-- Prove2me | Theorems.hex_bb.hex_df.Thm_AxiomaticProportionality_theorem_10_witness_coarsens_ejr_plus
-- name    : AxiomaticProportionality.theorem_10_witness_coarsens_ejr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:55.423166+00:00
-- url     : https://prove2.me/theorems/bbdfa43c-d3f6-5958-9996-fce199406c63
-- title:
--   Theorem 10 — cohesiveness-based, individually discontent lower quota extensions coarsen EJR+
-- statement:
--   Let $f$ be a lower quota extension and $w$ a witness function of $f$ such that $(f,w)$ is cohesiveness-based and satisfies individual discontentment. Then $\mathrm{EJR+}\subseteq f$.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Theorem 10, printed p. 15 (PDF p. 16)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

namespace AxiomaticProportionality

/-- **Theorem 10** (arXiv:2605.04612v1, printed p. 15, PDF p. 16). Let `f` be a lower quota extension
and `w` a witness function of `f` such that `(f, w)` is cohesiveness-based and satisfies individual
discontentment. Then `EJR+ ⊆ f`. (That `w` is a witness function of `f` is part of
`CohesivenessBased f w`.) -/
theorem theorem_10_witness_coarsens_ejr_plus (f : ProportionalityNotion) (w : WitnessFn)
    (hf : LowerQuotaExtension f) (hc : CohesivenessBased f w)
    (hd : IndividualDiscontentment f w) : Refines EJRPlus f := by sorry

end AxiomaticProportionality
