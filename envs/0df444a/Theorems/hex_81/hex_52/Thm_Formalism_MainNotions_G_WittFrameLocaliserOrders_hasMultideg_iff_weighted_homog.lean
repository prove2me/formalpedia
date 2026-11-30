-- Prove2me | Theorems.hex_81.hex_52.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_hasMultideg_iff_weighted_homog
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.hasMultideg_iff_weighted_homog
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:48:56.876545+00:00
-- url     : https://prove2.me/theorems/8152b718-82b0-4c3d-ac19-9c1a3c08c4d3
-- title:
--   Witt Frame Localiser Orders: has Multideg iff weighted homog
-- statement:
--   The Witt Frame Localiser Orders construction uses the has Multideg iff weighted homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1316-L1328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1316-L1328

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.hasMultideg_iff_weighted_homog {R : Type*} [CommRing R] (F : MvPolynomial (TV n' k) R) (d : Fin n' → ℕ) :
    HasMultideg F d ↔ IsWeightedHomogeneous (coordinatePositionWeight n' k) F d := by sorry
