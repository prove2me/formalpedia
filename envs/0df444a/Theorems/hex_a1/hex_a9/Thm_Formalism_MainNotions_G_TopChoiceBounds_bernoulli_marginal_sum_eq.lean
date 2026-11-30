-- Prove2me | Theorems.hex_a1.hex_a9.Thm_Formalism_MainNotions_G_TopChoiceBounds_bernoulli_marginal_sum_eq
-- name    : Formalism.MainNotions.G.TopChoiceBounds.bernoulli_marginal_sum_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:51:26.206425+00:00
-- url     : https://prove2.me/theorems/a1a9d02e-1214-5553-a1f8-d98c8d021312
-- title:
--   Top Choice Bounds: bernoulli marginal sum eq
-- statement:
--   The Top Choice Bounds construction uses the bernoulli marginal sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2263-L2334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2263-L2334

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem Formalism.MainNotions.G.TopChoiceBounds.bernoulli_marginal_sum_eq (δ : ℝ) (n : ℕ) (φ : ℕ → α) (hφ : Set.InjOn φ (range n : Set ℕ)) (F : Finset ℕ → ℝ) :
    ∑ T : Finset α, F ((range n).filter (fun i => φ i ∈ T)) * UnusedSlot33.bern δ T =
      ∑ S ∈ (range n).powerset, F S * (δ ^ S.card * (1 - δ) ^ (n - S.card)) := by sorry
