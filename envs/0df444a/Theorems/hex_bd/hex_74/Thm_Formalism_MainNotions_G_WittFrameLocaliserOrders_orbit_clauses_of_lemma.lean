-- Prove2me | Theorems.hex_bd.hex_74.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_orbit_clauses_of_lemma
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.orbit_clauses_of_lemma
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:56:26.640851+00:00
-- url     : https://prove2.me/theorems/bd7482ff-6ff4-539a-b6e6-2d0fbb74194f
-- title:
--   Witt Frame Localiser Orders: orbit clauses of lemma
-- statement:
--   The Witt Frame Localiser Orders construction uses the orbit clauses of lemma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2124-L2127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2124-L2127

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.orbit_clauses_of_lemma (D : Formalism.BasicNotions.D7) (hA : GoodOrbitPositions D) : bd_RestOrbit D := by sorry
