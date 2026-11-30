-- Prove2me | Theorems.hex_96.hex_9e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_isKeyProduct_mul
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.isKeyProduct_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:40:33.279449+00:00
-- url     : https://prove2.me/theorems/969eda44-00da-4969-83cc-ea68d6fde760
-- title:
--   Witt Frame Localiser Orders: is Key Product mul
-- statement:
--   The Witt Frame Localiser Orders construction uses the is Key Product mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4140-L4148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4140-L4148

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
variable {w Fr Q g}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.isKeyProduct_mul {A B : MvPolynomial (TV n' k) (KK O)} {s t : ℕ} (hA : bc_KP w Fr Q g A s)
    (hB : bc_KP w Fr Q g B t) : bc_KP w Fr Q g (A * B) (s + t) := by sorry
