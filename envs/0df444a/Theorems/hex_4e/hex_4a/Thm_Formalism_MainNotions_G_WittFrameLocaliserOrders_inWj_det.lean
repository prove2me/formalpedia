-- Prove2me | Theorems.hex_4e.hex_4a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_det
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:35:49.291467+00:00
-- url     : https://prove2.me/theorems/4e4a150e-1725-5e57-a542-25c8c9e2dc9b
-- title:
--   Witt Frame Localiser Orders: in Wj det
-- statement:
--   The Witt Frame Localiser Orders construction uses the in Wj det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L114-L120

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_det {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ (KK O))) (h : ∀ i j, InWj w (M i j) 0) :
    InWj w M.det 0 := by sorry
