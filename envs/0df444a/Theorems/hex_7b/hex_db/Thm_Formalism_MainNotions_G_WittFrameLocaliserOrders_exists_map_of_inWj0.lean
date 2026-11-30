-- Prove2me | Theorems.hex_7b.hex_db.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_exists_map_of_inWj0
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.exists_map_of_inWj0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:35:10.790594+00:00
-- url     : https://prove2.me/theorems/7bdb2f59-2e02-52f4-8c8d-a1de4a8cdacb
-- title:
--   Witt Frame Localiser Orders: exists map of in Wj0
-- statement:
--   The Witt Frame Localiser Orders construction uses the exists map of in Wj0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L126-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L126-L141

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.exists_map_of_inWj0 {P : MvPolynomial σ (KK O)} (hP : InWj w P 0) :
    ∃ h : MvPolynomial σ O, MvPolynomial.map (algebraMap O (KK O)) h = P ∧ h.vars ⊆ P.vars := by sorry
