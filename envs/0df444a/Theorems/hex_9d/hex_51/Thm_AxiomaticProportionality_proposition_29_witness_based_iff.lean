-- Prove2me | Theorems.hex_9d.hex_51.Thm_AxiomaticProportionality_proposition_29_witness_based_iff
-- name    : AxiomaticProportionality.proposition_29_witness_based_iff
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:12.065583+00:00
-- url     : https://prove2.me/theorems/9d51896d-e08b-565c-a487-18cea1886cea
-- title:
--   Proposition 29 — witness-based iff anonymous, neutral, independent of unapproved candidates and of losers
-- statement:
--   A proportionality notion is witness-based if and only if it is anonymous and neutral and satisfies independence of unapproved candidates and independence of losers.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: bijections σ : C → Ĉ onto an arbitrary candidate set Ĉ → σ : ℕ → ℕ with Set.InjOn σ C and Ĉ = σ(C); reason: every bijection onto a finite set of naturals extends to such a map
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 29, printed p. 33 (PDF p. 34)

import Mathlib
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_e6.hex_ed.Def_AxiomaticProportionality_Witness

namespace AxiomaticProportionality

/-- **Proposition 29** (arXiv:2605.04612v1, printed p. 33, PDF p. 34). A proportionality notion is
witness-based if and only if it is anonymous and neutral and satisfies independence of unapproved
candidates and independence of losers. -/
theorem proposition_29_witness_based_iff (f : ProportionalityNotion) :
    WitnessBased f ↔
      Anonymity f ∧ Neutrality f ∧ IndependenceOfUnapprovedCandidates f ∧ IndependenceOfLosers f := by sorry

end AxiomaticProportionality
