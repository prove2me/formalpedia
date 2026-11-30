-- Prove2me | Theorems.hex_a1.hex_66.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_onTops_weighted_component
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.onTops_weighted_component
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:05:36.188883+00:00
-- url     : https://prove2.me/theorems/a1665c4c-db6c-4794-a6a8-019221a5b41b
-- title:
--   Witt Frame Localiser Orders: on Tops weighted component
-- statement:
--   The Witt Frame Localiser Orders construction uses the on Tops weighted component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1339-L1348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1339-L1348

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
variable {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.onTops_weighted_component {r : ℕ} (Fr : Frames n' r) (d : Fin n' → ℕ) {P : MvPolynomial (TV n' k) (KK O)}
    (hP : OnTops Fr P) : OnTops Fr (weightedHomogeneousComponent (coordinatePositionWeight n' k) d P) := by sorry
