-- Prove2me | Theorems.hex_89.hex_67.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_lemma_of_plane_coordinates
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.order_lemma_of_plane_coordinates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:36:31.641303+00:00
-- url     : https://prove2.me/theorems/89671ead-4da3-5622-83af-775a61a2e0f8
-- title:
--   Witt Frame Localiser Orders: order lemma of plane coordinates
-- statement:
--   The Witt Frame Localiser Orders construction uses the order lemma of plane coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1671-L1672
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1671-L1672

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.order_lemma_of_plane_coordinates (D : Formalism.BasicNotions.D7) (hL1 : Conclusion1 D) (hT : RawTermOnTops D) (hC : DifferenceClaimInCoordinates D) : Conclusion4 D := by sorry
