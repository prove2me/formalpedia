-- Prove2me | Theorems.hex_8c.hex_b2.Thm_GlobalTheory_T_kollarTwoPointSeparation_of_nadelVanishing
-- name    : GlobalTheory.T.kollarTwoPointSeparation_of_nadelVanishing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:25:20.801308+00:00
-- url     : https://prove2.me/theorems/8cb261e3-4a65-5c8d-b243-a6fe2b6a23c9
-- title:
--   T: kollar Two Point Separation of nadel Vanishing
-- statement:
--   The T construction uses the kollar Two Point Separation of nadel Vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KollarTwoPointSeparationOfNadelVanishingStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KollarTwoPointSeparationOfNadelVanishingStatement.lean#L12-L13

import Mathlib
import Definitions.hex_11.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KollarTwoPointSeparationOfNadelVanishing
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_fc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KollarTwoPointSeparationOfNadelVanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kollarTwoPointSeparation_of_nadelVanishing : GlobalTheory.Published.Principalisation → GlobalTheory.Published.NadelVanishingPair → GlobalTheory.Published.NefNumerics → GlobalTheory.Published.PointSeparationPair := by sorry
