-- Prove2me | Theorems.hex_60.hex_c2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_pairing_order_of_planes_and_rows
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.pairing_order_of_planes_and_rows
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:09:53.816279+00:00
-- url     : https://prove2.me/theorems/60c22af4-5b5f-4606-8ad8-b6135fb5fc82
-- title:
--   Witt Frame Localiser Orders: pairing order of planes and rows
-- statement:
--   The Witt Frame Localiser Orders construction uses the pairing order of planes and rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3471-L3527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3471-L3527

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.pairing_order_of_planes_and_rows (D : Formalism.BasicNotions.D7) (h1 : RowsPairOnPlanes) (h2 : RowsEvenTopsInWindow) : PointsLemma D := by sorry
