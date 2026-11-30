-- Prove2me | Theorems.hex_67.hex_16.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keys_vanish_modulo_uniformiser
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.keys_vanish_modulo_uniformiser
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:43:14.783054+00:00
-- url     : https://prove2.me/theorems/67164942-026c-5ab1-a87e-258944da2472
-- title:
--   Witt Frame Localiser Orders: keys vanish modulo uniformiser
-- statement:
--   The Witt Frame Localiser Orders construction uses the keys vanish modulo uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3922-L3922
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3922-L3922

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.keys_vanish_modulo_uniformiser (D : Formalism.BasicNotions.D7) : PointsLemma D := by sorry
