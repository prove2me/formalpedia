-- Prove2me | Theorems.hex_bf.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_normDeg_zero
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_normDeg_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:54:54.728301+00:00
-- url     : https://prove2.me/theorems/bfa87560-999f-5912-80b1-d0932dfb6751
-- title:
--   Witt Frame Localiser Orders: bx norm Deg zero
-- statement:
--   The Witt Frame Localiser Orders construction uses the bx norm Deg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3950-L3951
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3950-L3951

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
variable {O : Type} [CommRing O] [IsDomain O] {n' k : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_normDeg_zero (r : ℕ) : normDeg r (0 : TV n' k →₀ ℕ) = 0 := by sorry
