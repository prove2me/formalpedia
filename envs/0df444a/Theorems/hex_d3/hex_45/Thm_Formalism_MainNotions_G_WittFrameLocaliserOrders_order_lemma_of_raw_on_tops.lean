-- Prove2me | Theorems.hex_d3.hex_45.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_lemma_of_raw_on_tops
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.order_lemma_of_raw_on_tops
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:03:39.289129+00:00
-- url     : https://prove2.me/theorems/d3455280-d226-41e6-83f7-2c99b15e4d7a
-- title:
--   Witt Frame Localiser Orders: order lemma of raw on tops
-- statement:
--   The Witt Frame Localiser Orders construction uses the order lemma of raw on tops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4750-L4751
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4750-L4751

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.order_lemma_of_raw_on_tops (D : Formalism.BasicNotions.D7) (hT : RawTermOnTops D) : Conclusion4 D := by sorry
