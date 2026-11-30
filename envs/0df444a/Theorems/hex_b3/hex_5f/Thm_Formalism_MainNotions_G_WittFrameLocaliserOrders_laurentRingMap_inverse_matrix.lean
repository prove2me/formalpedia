-- Prove2me | Theorems.hex_b3.hex_5f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_laurentRingMap_inverse_matrix
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.laurentRingMap_inverse_matrix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:25.100136+00:00
-- url     : https://prove2.me/theorems/b35f1672-0004-40c4-8e93-b201848f427b
-- title:
--   Witt Frame Localiser Orders: laurent Ring Map inverse matrix
-- statement:
--   The Witt Frame Localiser Orders construction uses the laurent Ring Map inverse matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5677-L5683
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5677-L5683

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
variable (R0 : Type) [CommRing R0] [IsDomain R0] (n : ℕ)
local notation "K0" => FractionRing R0

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.laurentRingMap_inverse_matrix : (gLinv R0 n).map (laurentRingMap R0 n) = gLinv K0 n := by sorry
