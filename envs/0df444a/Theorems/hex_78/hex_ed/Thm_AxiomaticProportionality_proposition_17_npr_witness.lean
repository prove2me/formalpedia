-- Prove2me | Theorems.hex_78.hex_ed.Thm_AxiomaticProportionality_proposition_17_npr_witness
-- name    : AxiomaticProportionality.proposition_17_npr_witness
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:02.040491+00:00
-- url     : https://prove2.me/theorems/78ede0bb-22e6-5814-83b7-9268dfde48ca
-- title:
--   Proposition 17 — NPR: cohesiveness-based natural witness, but no individually discontent witness function
-- statement:
--   NPR together with its natural witness function is cohesiveness-based. There is no witness function $w$ of NPR such that $(\mathrm{NPR},w)$ satisfies individual discontentment.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
--   - reading: natural witness of NPR (not printed) → wNPR: ℓ-large N′ ⊆ N_c (c ∈ C ∖ W, ℓ ∈ [k]) with ∑_{i∈N′}|A_i ∩ W| + |N′| ≤ ℓ|N′|, i.e. average ≤ ℓ − 1; reason: these are exactly the groups that violate g_ε-representativeness for every ε > 0, so W ∈ NPR(I) iff no such group exists
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 17, printed p. 25 (PDF p. 26)

import Mathlib
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

namespace AxiomaticProportionality

/-- **Proposition 17** (arXiv:2605.04612v1, printed p. 25, PDF p. 26). NPR together with its natural
witness function is cohesiveness-based. There is no witness function `w` of NPR such that
`(NPR, w)` satisfies individual discontentment. -/
theorem proposition_17_npr_witness :
    CohesivenessBased NPR wNPR ∧ ¬∃ w : WitnessFn, IndividualDiscontentment NPR w := by sorry

end AxiomaticProportionality
