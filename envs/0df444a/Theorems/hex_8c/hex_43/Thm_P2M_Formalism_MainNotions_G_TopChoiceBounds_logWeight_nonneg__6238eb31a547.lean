-- Prove2me | Theorems.hex_8c.hex_43.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_logWeight_nonneg__6238eb31a547
-- name    : P2M_Formalism_MainNotions_G_TopChoiceBounds_logWeight_nonneg__6238eb31a547
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:55.325495+00:00
-- url     : https://prove2.me/theorems/8c432ea0-6f44-55d7-baf8-683ccb72aff9
-- title:
--   P2 M Formalism Main Notions G Top Choice Bounds log Weight nonneg  6238eb31a547: P2 M Formalism Main Notions G Top Choice Bounds log Weight nonneg  6238eb31a547
-- statement:
--   The P2 M Formalism Main Notions G Top Choice Bounds log Weight nonneg  6238eb31a547 construction uses the P2 M Formalism Main Notions G Top Choice Bounds log Weight nonneg  6238eb31a547 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3847-L3849
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3847-L3849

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
variable {D : D7} {L : SizeData₂ D}
open NumberField IsDedekindDomain

theorem P2M_Formalism_MainNotions_G_TopChoiceBounds_logWeight_nonneg__6238eb31a547 {D : D7} (w : D.what₂.places.Pl) : 0 ≤ SizeData₂.lwP w := by sorry

alias «Formalism».«MainNotions».«G».«TopChoiceBounds».«logWeight_nonneg₂» := P2M_Formalism_MainNotions_G_TopChoiceBounds_logWeight_nonneg__6238eb31a547
