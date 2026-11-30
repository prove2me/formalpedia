-- Prove2me | Theorems.hex_b0.hex_c1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_uniformiser_variable_pow_split
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.uniformiser_variable_pow_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:46.96161+00:00
-- url     : https://prove2.me/theorems/b0c10114-ff18-5612-ae2f-f421a5dcbb61
-- title:
--   Witt Frame Localiser Orders: uniformiser variable pow split
-- statement:
--   The Witt Frame Localiser Orders construction uses the uniformiser variable pow split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3310-L3312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3310-L3312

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.uniformiser_variable_pow_split (w : O) (v : TV n' k) (P : ℕ) (hP : 2 ≤ P) :
    (C w * X v : MvPolynomial (TV n' k) O) ^ P = C (w ^ 2) * (C (w ^ (P - 2)) * X v ^ P) := by sorry
