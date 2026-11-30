-- Prove2me | Theorems.hex_70.hex_5e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_filtration_mul
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.order_filtration_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:36:32.505403+00:00
-- url     : https://prove2.me/theorems/705ef3aa-a264-52a5-8929-b7bae488e552
-- title:
--   Witt Frame Localiser Orders: order filtration mul
-- statement:
--   The Witt Frame Localiser Orders construction uses the order filtration mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L870-L877
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L870-L877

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.order_filtration_mul {E1 E2 : ℕ} {P1 P2 : MvPolynomial (TV n' k) (KK O)} (h1 : P1 ∈ uniformiserOrderFiltration w Fr E1)
    (h2 : P2 ∈ uniformiserOrderFiltration w Fr E2) : P1 * P2 ∈ uniformiserOrderFiltration w Fr (E1 + E2) := by sorry
