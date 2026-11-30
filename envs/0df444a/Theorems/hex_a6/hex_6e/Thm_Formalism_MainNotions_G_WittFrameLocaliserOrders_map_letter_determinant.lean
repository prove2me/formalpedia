-- Prove2me | Theorems.hex_a6.hex_6e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_map_letter_determinant
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.map_letter_determinant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:13:16.654996+00:00
-- url     : https://prove2.me/theorems/a66ed96b-3105-4ef5-aa16-84c8086fa1d9
-- title:
--   Witt Frame Localiser Orders: map letter determinant
-- statement:
--   The Witt Frame Localiser Orders construction uses the map letter determinant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4845-L4851
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4845-L4851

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.map_letter_determinant {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {ι : Type} {r : ℕ} (A : Fin r → ι) :
    MvPolynomial.map φ (letterDeterminant R A) = letterDeterminant S A := by sorry
