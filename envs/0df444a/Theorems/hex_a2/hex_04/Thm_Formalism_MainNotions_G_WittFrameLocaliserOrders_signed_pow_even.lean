-- Prove2me | Theorems.hex_a2.hex_04.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_signed_pow_even
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.signed_pow_even
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:55:51.712042+00:00
-- url     : https://prove2.me/theorems/a204705a-8354-5a51-89e9-b02dd3982bbe
-- title:
--   Witt Frame Localiser Orders: signed pow even
-- statement:
--   The Witt Frame Localiser Orders construction uses the signed pow even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L370-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L370-L374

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.signed_pow_even {A : Type} [CommRing A] {r : ℕ} (σ : Equiv.Perm (Fin r)) (a : A) (n : ℕ) (hn : Even n) :
    ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : A) * a) ^ n = a ^ n := by sorry
