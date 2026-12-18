-- Prove2me | Theorems.hex_a6.hex_f6.Thm_PluralismPairwise_Main_corollary_3_4
-- name    : PluralismPairwise.Main.corollary_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:30.868485+00:00
-- url     : https://prove2.me/theorems/a6f6975b-0d8e-533c-91b9-b9e02de1ecb2
-- title:
--   Corollary 3.4 — erasure by separable-consistent decoders (corrected: positive remaining weight)
-- statement:
--   Under Theorem 3.3's hypotheses, assume the original utilities are normalized and every priority outside $J$ is perfectly separable. The reduced model is a perfect separable rationalization for every link. Consequently, every separable-consistent decoder applied to every exhaustive transcript whose per-query empirical frequencies converge to the original zero-threshold response distribution returns a perfect separable rationalization.
--
--   Differences from the source:
--   - correction: the source omits positivity of the remaining weight → Lean requires it; reason: the reduced model's normalization denominator must be positive
--   - correction: source perfect inseparability includes equal-output queries → Lean uses distinct-output queries; reason: the printed premise is impossible there
--   - encoding: the source says a transcript is generated under the model → Lean requires every query infinitely often and convergence of its empirical response frequencies; reason: this is the paper's own infinite-data gloss and prevents a vacuous generated-under predicate
--   - encoding: a decoder returns a model in $\mathcal M_{sep}$ → Lean's decoder returns, for each transcript, a model with some number $n$ of priorities indexed by `Fin n`; reason: this is the source's $[m]$-indexed model class with a transcript-dependent number of priorities
-- source:
--   arXiv:2607.02672v2, Corollary 3.4, p. 18 (PDF 19)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Corollary 3.4, p. 18 (PDF 19), with the same positive
remaining-weight correction as Theorem 3.3. -/
theorem corollary_3_4 {X : Type*} [Fintype X] [DecidableEq X]
    {Y : X → Type*} [∀ x, Fintype (Y x)] [∀ x, DecidableEq (Y x)]
    {I : Type*} [Fintype I] [DecidableEq I]
    (phi : RuleAggregator (Rule X Y)) (hperm : PermutationInvariant phi)
    (M : PriorityModel I (Rule X Y)) (hmodel : IsPriorityModel M) (hnorm : IsNormalized M)
    (J : Finset I) (hJ : J.Nonempty)
    (hinsep : ∀ j ∈ J, PerfectlyInseparablePriority M j)
    (hsep : ∀ j, j ∉ J → PerfectlySeparablePriority M j)
    (hremain : 0 < remainingWeight M (↑J : Set I)) (h : LinkFunction) :
    IsPerfectSeparableRationalization h phi M (removePriorities M (↑J : Set I)) ∧
    ∀ D : Decoder X Y,
      SeparableConsistent h phi D → ∀ beta, 0 < beta → ∀ T,
        Exhaustive T → GeneratedUnder T (zeroResponse h beta phi M) →
        IsPerfectSeparableRationalization h phi M (D T).2 := by sorry

end PluralismPairwise.Main
