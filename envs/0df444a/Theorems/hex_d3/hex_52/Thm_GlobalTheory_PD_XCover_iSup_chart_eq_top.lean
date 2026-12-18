-- Prove2me | Theorems.hex_d3.hex_52.Thm_GlobalTheory_PD_XCover_iSup_chart_eq_top
-- name    : GlobalTheory.PD.XCover.iSup_chart_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:12:57.817025+00:00
-- url     : https://prove2.me/theorems/d352ccec-1e11-50f9-830a-38467c43fee6
-- title:
--   XCover: i Sup chart eq top
-- statement:
--   The XCover construction uses the i Sup chart eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PairwiseDisjointTriangularCells.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PairwiseDisjointTriangularCells.lean#L25-L27

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_e2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairwiseDisjointTriangularCells
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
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

theorem GlobalTheory.PD.XCover.iSup_chart_eq_top (d : ℕ) : ⨆ i, chart d i = ⊤ := by sorry
