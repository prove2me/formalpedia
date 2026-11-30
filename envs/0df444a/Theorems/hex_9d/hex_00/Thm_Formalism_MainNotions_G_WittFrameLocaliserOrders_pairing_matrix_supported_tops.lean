-- Prove2me | Theorems.hex_9d.hex_00.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_pairing_matrix_supported_tops
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.pairing_matrix_supported_tops
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:20:17.188464+00:00
-- url     : https://prove2.me/theorems/9d008dbc-2d72-5359-aa2e-92bd88845fdc
-- title:
--   Witt Frame Localiser Orders: pairing matrix supported tops
-- statement:
--   The Witt Frame Localiser Orders construction uses the pairing matrix supported tops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3382-L3385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3382-L3385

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.pairing_matrix_supported_tops (Fr : Frames n' r) (hrk : r ≤ k) (hn : Even n') (s : ℤ) (hA : RowsEvenTopsBefore Fr s) (l i : Fin r) :
    topPairingMatrix p O Fr hrk s l i ∈ supported O {v : TV n' k | IsT r v} := by sorry
