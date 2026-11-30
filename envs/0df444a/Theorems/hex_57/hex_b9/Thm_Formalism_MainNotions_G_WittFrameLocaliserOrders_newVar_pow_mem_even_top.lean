-- Prove2me | Theorems.hex_57.hex_b9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_newVar_pow_mem_even_top
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.newVar_pow_mem_even_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:55:44.749169+00:00
-- url     : https://prove2.me/theorems/57b96864-1c4e-5972-8df0-80e91ed5e142
-- title:
--   Witt Frame Localiser Orders: new Var pow mem even top
-- statement:
--   The Witt Frame Localiser Orders construction uses the new Var pow mem even top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L920-L951
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L920-L951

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.newVar_pow_mem_even_top (v : TV n' k) (hv : v.1 ∈ Fr.TT) (he : Even v.1.val) (P : ℕ) (hP : 1 ≤ P) :
    newVar w r v ^ P ∈ uniformiserOrderFiltration w Fr (if r ≤ v.2.val then 1 else 0) := by sorry
