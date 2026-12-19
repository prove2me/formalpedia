-- Prove2me | Theorems.hex_c5.hex_39.Thm_AxiomaticProportionality_proposition_19_npr_profile
-- name    : AxiomaticProportionality.proposition_19_npr_profile
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:01.963364+00:00
-- url     : https://prove2.me/theorems/c5396ac4-a710-5f9b-ba91-0c5036c6a69c
-- title:
--   Proposition 19 — NPR satisfies all axioms of Corollary 11 except individual discontentment
-- statement:
--   NPR with its natural witness is witness-based and cohesiveness-based, is a lower quota extension, and satisfies monotonicity and independence of approval swaps. No witness function for NPR satisfies individual discontentment.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
--   - reading: natural witness of NPR (not printed) → wNPR: ℓ-large N′ ⊆ N_c (c ∈ C ∖ W, ℓ ∈ [k]) with ∑_{i∈N′}|A_i ∩ W| + |N′| ≤ ℓ|N′|, i.e. average ≤ ℓ − 1; reason: these are exactly the groups that violate g_ε-representativeness for every ε > 0, so W ∈ NPR(I) iff no such group exists
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 19, printed p. 27 (PDF p. 28)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

namespace AxiomaticProportionality

/-- **Proposition 19** (arXiv:2605.04612v1, printed p. 27, PDF p. 28). NPR with its natural witness is
witness-based and cohesiveness-based, is a lower quota extension, and satisfies monotonicity and
independence of approval swaps. There is no witness function for NPR satisfying individual
discontentment. -/
theorem proposition_19_npr_profile :
    IsWitnessFunction NPR wNPR ∧ CohesivenessBased NPR wNPR ∧ LowerQuotaExtension NPR ∧
      Monotonicity NPR ∧ IndependenceOfApprovalSwaps NPR ∧
      ¬∃ w : WitnessFn, IndividualDiscontentment NPR w := by sorry

end AxiomaticProportionality
