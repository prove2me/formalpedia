-- Prove2me | Theorems.hex_9e.hex_8f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twist_alpha_le_bound
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.twist_alpha_le_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:56:37.795281+00:00
-- url     : https://prove2.me/theorems/9e8f132e-13d4-5746-99a4-c715d976fa93
-- title:
--   Witt Frame Localiser Orders: twist alpha le bound
-- statement:
--   The Witt Frame Localiser Orders construction uses the twist alpha le bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5132-L5139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5132-L5139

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.twist_alpha_le_bound {n' r : ℕ} [NeZero n'] (p : ℕ) (Fr : Frames n' r) (k Q : ℕ) (hT : TwistBound p Fr Q) (j : ℤ) :
    alpha p Fr k j ≤ 1 + r * k * Q := by sorry
