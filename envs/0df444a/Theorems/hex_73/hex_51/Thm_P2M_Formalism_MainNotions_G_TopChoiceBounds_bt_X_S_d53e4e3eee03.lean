-- Prove2me | Theorems.hex_73.hex_51.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_bt_X_S_d53e4e3eee03
-- name    : P2M_Formalism_MainNotions_G_TopChoiceBounds_bt_X_S_d53e4e3eee03
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:58.839054+00:00
-- url     : https://prove2.me/theorems/73511352-e439-5bb3-bacd-06b354a71fbf
-- title:
--   P2 M Formalism Main Notions G Top Choice Bounds bt X S d53e4e3eee03: P2 M Formalism Main Notions G Top Choice Bounds bt X S d53e4e3eee03
-- statement:
--   The P2 M Formalism Main Notions G Top Choice Bounds bt X S d53e4e3eee03 construction uses the P2 M Formalism Main Notions G Top Choice Bounds bt X S d53e4e3eee03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3997-L4000
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3997-L4000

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

theorem P2M_Formalism_MainNotions_G_TopChoiceBounds_bt_X_S_d53e4e3eee03 (s : Scale) : s.X' ≤ Real.exp (s.x ^ (s.eps / 2)) := by sorry

alias «Formalism».«MainNotions».«G».«TopChoiceBounds».«bt_X'S» := P2M_Formalism_MainNotions_G_TopChoiceBounds_bt_X_S_d53e4e3eee03
