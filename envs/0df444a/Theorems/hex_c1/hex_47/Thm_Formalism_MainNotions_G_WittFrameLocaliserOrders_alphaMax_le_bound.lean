-- Prove2me | Theorems.hex_c1.hex_47.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_alphaMax_le_bound
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.alphaMax_le_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:01:52.570703+00:00
-- url     : https://prove2.me/theorems/c147ad2d-c65d-4d6b-b1ae-fe6e6cbae759
-- title:
--   Witt Frame Localiser Orders: alpha Max le bound
-- statement:
--   The Witt Frame Localiser Orders construction uses the alpha Max le bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5141-L5143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5141-L5143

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.alphaMax_le_bound {n' r : ℕ} [NeZero n'] (p : ℕ) (Fr : Frames n' r) (k Q : ℕ) (hT : TwistBound p Fr Q) :
    alphaMax p Fr k ≤ 1 + r * k * Q := by sorry
