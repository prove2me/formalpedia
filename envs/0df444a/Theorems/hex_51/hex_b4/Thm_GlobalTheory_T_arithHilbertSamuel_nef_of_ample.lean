-- Prove2me | Theorems.hex_51.hex_b4.Thm_GlobalTheory_T_arithHilbertSamuel_nef_of_ample
-- name    : GlobalTheory.T.arithHilbertSamuel_nef_of_ample
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:13:28.58908+00:00
-- url     : https://prove2.me/theorems/51b4a362-a853-52b7-9fb8-2384954858c3
-- title:
--   T: arith Hilbert Samuel nef of ample
-- statement:
--   The T construction uses the arith Hilbert Samuel nef of ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelNefOfAmpleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelNefOfAmpleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_d4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelNefOfAmple
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_cc.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelNefOfAmpleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arithHilbertSamuel_nef_of_ample : GlobalTheory.Published.ArCalc → AmpleHS → SemiPull → GlobalTheory.Published.ArithHilbertSamuel := by sorry
