-- Prove2me | Theorems.hex_7e.hex_b6.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_real_br
-- name    : Formalism.MainNotions.G.TopChoiceBounds.bt_real_br
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:51:51.39513+00:00
-- url     : https://prove2.me/theorems/7eb67770-b76e-5358-ae98-e9a8ccb3ff11
-- title:
--   Top Choice Bounds: bt real br
-- statement:
--   The Top Choice Bounds construction uses the bt real br property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3043-L3080
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3043-L3080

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

theorem Formalism.MainNotions.G.TopChoiceBounds.bt_real_br {S Q DI kappaThresholdTwo N k lb c n' B : ℝ} (hS : 40 ≤ S) (hQ0 : 0 ≤ Q) (hQ : Q ≤ S) (hD0 : 0 ≤ DI)
    (hD : DI ≤ S ^ 13) (ht0 : 0 ≤ kappaThresholdTwo) (ht : kappaThresholdTwo ≤ S) (hN0 : 0 ≤ N) (hN : N ≤ S ^ 2) (hk0 : 0 ≤ k) (hk : k ≤ S)
    (hl0 : 0 ≤ lb) (hl : lb ≤ S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hn0 : 0 ≤ n') (hn : n' ≤ S) (hB : S ^ 20 ≤ B) :
    Q * (8 * (DI + 1) + kappaThresholdTwo * N * k * lb + 4 * N * c + 2 * n' * c) + k * Q + k * lb + c ≤ B := by sorry
