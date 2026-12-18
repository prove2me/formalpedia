-- Prove2me | Theorems.hex_c7.hex_0c.Thm_GlobalTheory_PD_XCover_inf_chart_eq
-- name    : GlobalTheory.PD.XCover.inf_chart_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:06:39.847827+00:00
-- url     : https://prove2.me/theorems/c70cfa11-692d-589b-8c26-fc049286a568
-- title:
--   XCover: inf chart eq
-- statement:
--   The XCover construction uses the inf chart eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PairwiseDisjointTriangularCells.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PairwiseDisjointTriangularCells.lean#L29-L34

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_e2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairwiseDisjointTriangularCells
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PD.XCover
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.XCover
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial

theorem GlobalTheory.PD.XCover.inf_chart_eq (d : ℕ) (I : Finset (Fin (d + 1))) :
    I.inf (fun i => chart d i) = Proj.basicOpen (homogeneousSubmodule (Fin (d + 1)) ℂ) (∏ i ∈ I, X i) := by sorry
