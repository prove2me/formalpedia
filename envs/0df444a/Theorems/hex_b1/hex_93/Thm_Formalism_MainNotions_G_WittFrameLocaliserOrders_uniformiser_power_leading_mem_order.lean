-- Prove2me | Theorems.hex_b1.hex_93.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_uniformiser_power_leading_mem_order
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.uniformiser_power_leading_mem_order
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:46.607293+00:00
-- url     : https://prove2.me/theorems/b19358de-ee1c-5971-aa66-f0cefcd0cdd1
-- title:
--   Witt Frame Localiser Orders: uniformiser power leading mem order
-- statement:
--   The Witt Frame Localiser Orders construction uses the uniformiser power leading mem order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3115-L3117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3115-L3117

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.uniformiser_power_leading_mem_order {O : Type} [CommRing O] [IsDomain O] (w : O) (j : ℕ) (P : MvPolynomial (TV n' k) O) :
    InWj w (MvPolynomial.map (algebraMap O (KK O)) (C (w ^ j) * P)) j := by sorry
