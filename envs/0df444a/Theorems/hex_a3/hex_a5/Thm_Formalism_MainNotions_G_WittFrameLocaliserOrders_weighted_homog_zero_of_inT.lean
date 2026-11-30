-- Prove2me | Theorems.hex_a3.hex_a5.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weighted_homog_zero_of_inT
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.weighted_homog_zero_of_inT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:41:22.674778+00:00
-- url     : https://prove2.me/theorems/a3a50f8a-7a40-4920-a5ae-f44998bdc7d0
-- title:
--   Witt Frame Localiser Orders: weighted homog zero of in T
-- statement:
--   The Witt Frame Localiser Orders construction uses the weighted homog zero of in T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3091-L3103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3091-L3103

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.weighted_homog_zero_of_inT {R : Type*} [CommRing R] (r : ℕ) (h : MvPolynomial (TV n' k) R)
    (hh : h ∈ supported R {v : TV n' k | IsT r v}) : IsWeightedHomogeneous (normalVariableWeight n' k r) h 0 := by sorry
