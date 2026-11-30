-- Prove2me | Theorems.hex_4a.hex_80.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_filtration_antitone
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.order_filtration_antitone
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:38:26.203743+00:00
-- url     : https://prove2.me/theorems/4a8068d0-a8d6-5184-b4c4-cac596ff66d7
-- title:
--   Witt Frame Localiser Orders: order filtration antitone
-- statement:
--   The Witt Frame Localiser Orders construction uses the order filtration antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L890-L894
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L890-L894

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
variable {O : Type} [CommRing O] [IsDomain O] {n' r k : ℕ} (w : O) (Fr : Frames n' r)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.order_filtration_antitone {E E' : ℕ} (h : E' ≤ E) {P : MvPolynomial (TV n' k) (KK O)} (hP : P ∈ uniformiserOrderFiltration w Fr E) :
    P ∈ uniformiserOrderFiltration w Fr E' := by sorry
