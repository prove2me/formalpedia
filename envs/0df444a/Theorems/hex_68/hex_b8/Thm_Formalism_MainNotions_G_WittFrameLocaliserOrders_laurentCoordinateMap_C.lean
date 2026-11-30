-- Prove2me | Theorems.hex_68.hex_b8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_laurentCoordinateMap_C
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.laurentCoordinateMap_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:11:34.842774+00:00
-- url     : https://prove2.me/theorems/68b89528-4895-420a-805c-c300bb854310
-- title:
--   Witt Frame Localiser Orders: laurent Coordinate Map C
-- statement:
--   The Witt Frame Localiser Orders construction uses the laurent Coordinate Map C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5647-L5649
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5647-L5649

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.laurentCoordinateMap_C (x : GLCoord R0 n) : laurentRingMap R0 n (LaurentPolynomial.C x) = LaurentPolynomial.C (glCoordRingMap R0 n x) := by sorry
