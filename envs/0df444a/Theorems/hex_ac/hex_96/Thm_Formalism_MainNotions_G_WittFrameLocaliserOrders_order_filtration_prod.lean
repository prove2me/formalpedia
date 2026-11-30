-- Prove2me | Theorems.hex_ac.hex_96.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_filtration_prod
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.order_filtration_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:36:33.834686+00:00
-- url     : https://prove2.me/theorems/ac96b4eb-5608-5145-81be-f43b0dc008d1
-- title:
--   Witt Frame Localiser Orders: order filtration prod
-- statement:
--   The Witt Frame Localiser Orders construction uses the order filtration prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L912-L918
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L912-L918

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.order_filtration_prod {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (TV n' k) (KK O)) (E : ι → ℕ)
    (h : ∀ i ∈ s, P i ∈ uniformiserOrderFiltration w Fr (E i)) : ∏ i ∈ s, P i ∈ uniformiserOrderFiltration w Fr (∑ i ∈ s, E i) := by sorry
