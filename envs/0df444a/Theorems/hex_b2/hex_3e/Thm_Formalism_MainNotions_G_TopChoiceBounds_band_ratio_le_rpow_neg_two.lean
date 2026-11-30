-- Prove2me | Theorems.hex_b2.hex_3e.Thm_Formalism_MainNotions_G_TopChoiceBounds_band_ratio_le_rpow_neg_two
-- name    : Formalism.MainNotions.G.TopChoiceBounds.band_ratio_le_rpow_neg_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:51:21.933107+00:00
-- url     : https://prove2.me/theorems/b23ea678-a63a-593e-8dcb-436c02540155
-- title:
--   Top Choice Bounds: band ratio le rpow neg two
-- statement:
--   The Top Choice Bounds construction uses the band ratio le rpow neg two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2116-L2190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2116-L2190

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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions

theorem Formalism.MainNotions.G.TopChoiceBounds.band_ratio_le_rpow_neg_two {D : D7} (L : SizeData₂ D) (K : Consts) (hKn : K.Nonneg) (hN : SizeN L) (hK : SizeK L)
    (hN1 : (N1 L.sc : ℝ) ≤ L.sc.x ^ (L.sc.eps / 100)) (hlog : Real.log L.sc.x ≤ L.sc.x ^ L.sc.eps)
    (hc : 2 * (8 + K.rho) * K.La ≤ L.sc.x ^ (1 / 2 : ℝ)) : rho D K L.sc ≤ L.sc.x ^ (-2 : ℝ) := by sorry
