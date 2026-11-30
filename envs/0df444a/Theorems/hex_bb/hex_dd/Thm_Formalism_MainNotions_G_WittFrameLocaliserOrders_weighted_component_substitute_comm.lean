-- Prove2me | Theorems.hex_bb.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weighted_component_substitute_comm
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.weighted_component_substitute_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:49:03.530724+00:00
-- url     : https://prove2.me/theorems/bbdd906f-34e5-4988-b08c-5c2a4755641e
-- title:
--   Witt Frame Localiser Orders: weighted component substitute comm
-- statement:
--   The Witt Frame Localiser Orders construction uses the weighted component substitute comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1389-L1402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1389-L1402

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
variable {n' k : ℕ}
variable {O : Type} [CommRing O] [IsDomain O]
variable {p : ℕ} [Fact p.Prime] [NeZero n'] [Algebra (WF p n') O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.weighted_component_substitute_comm (w : O) (r : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n')) (d : Fin n' → ℕ)
    (F : MvPolynomial (TV n' k) (KK O)) :
    weightedHomogeneousComponent (coordinatePositionWeight n' k) d (subst p n' O w n' r g F) =
      subst p n' O w n' r g (weightedHomogeneousComponent (coordinatePositionWeight n' k) d F) := by sorry
