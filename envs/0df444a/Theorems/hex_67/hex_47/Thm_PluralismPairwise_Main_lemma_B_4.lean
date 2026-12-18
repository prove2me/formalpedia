-- Prove2me | Theorems.hex_67.hex_47.Thm_PluralismPairwise_Main_lemma_B_4
-- name    : PluralismPairwise.Main.lemma_B_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:10.396916+00:00
-- url     : https://prove2.me/theorems/6747454a-f1ed-5370-8c27-c8624a0328a7
-- title:
--   Lemma B.4 — indistinguishable separable models share optimal rules
-- statement:
--   Any two perfectly separable finite priority models that are uniformly scale-free indistinguishable for a link function and a unanimous rule aggregator have exactly the same aggregate-utility maximizers over every subset of rules, including empty subsets.
--
--   Differences from the source:
--   - reading: scale-free indistinguishability could allow a different rescaling at each query → Lean requires one positive rescaling for all queries in each direction; reason: the proof derives a single positive proportionality constant and is false under the per-query reading
-- source:
--   arXiv:2607.02672v2, Lemma B.4, p. 47 (PDF 48)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Lemma B.4, p. 47 (PDF 48). -/
theorem lemma_B_4 {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*}
    [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {I I' : Type*} [Fintype I] [Fintype I']
    (h : LinkFunction) (phi : RuleAggregator (Rule X Y)) (hunanimous : Unanimous phi)
    (M : PriorityModel I (Rule X Y)) (M' : PriorityModel I' (Rule X Y))
    (hmodel : IsPriorityModel M) (hmodel' : IsPriorityModel M')
    (hnorm : IsNormalized M) (hnorm' : IsNormalized M')
    (hsep : PerfectlySeparableModel M) (hsep' : PerfectlySeparableModel M')
    (hind : ScaleFreeIndistinguishable h phi M M') :
    ∀ S : Set (Rule X Y),
      argMaxOn S (aggregateUtility M) = argMaxOn S (aggregateUtility M') := by sorry

end PluralismPairwise.Main
