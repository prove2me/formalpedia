-- Prove2me | Theorems.hex_8d.hex_c3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_prod
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:32:51.864216+00:00
-- url     : https://prove2.me/theorems/8dc3e330-3526-4665-b1fb-190e4152c2b1
-- title:
--   Witt Frame Localiser Orders: in Wj prod
-- statement:
--   The Witt Frame Localiser Orders construction uses the in Wj prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L99-L105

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
variable {O : Type*} [CommRing O] [IsDomain O] {σ : Type*} {w : O}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_prod {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial σ (KK O)) (e : ι → ℕ)
    (h : ∀ i ∈ s, InWj w (P i) (e i)) : InWj w (∏ i ∈ s, P i) (∑ i ∈ s, e i) := by sorry
