-- Prove2me | Theorems.hex_75.hex_cc.Thm_GlobalTheory_ConjPeriodChart_differentiableAt_conj_comp_pt
-- name    : GlobalTheory.ConjPeriodChart.differentiableAt_conj_comp_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:30:02.746616+00:00
-- url     : https://prove2.me/theorems/75cc36b8-3421-55e1-a08a-9ec1d27638c0
-- title:
--   Conj Period Chart: differentiable At conj comp pt
-- statement:
--   The Conj Period Chart construction uses the differentiable At conj comp pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartConjugate.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartConjugate.lean#L42-L53

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_06.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartConjugate
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0 dflat herm)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas IsType IsReal Alt delAt dbarAt)
open GlobalTheory.ConjChart (conjCoord conjPts conjChart)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConjPeriodChart

theorem GlobalTheory.ConjPeriodChart.differentiableAt_conj_comp_pt {D g : ℕ} {F : Pt (V D) g → ℂ} {P : Pt (V D) g}
    (h : DifferentiableAt ℂ F (conjCoord D P.1, star P.2)) :
    DifferentiableAt ℂ (fun Q : Pt (V D) g => starRingEnd ℂ (F (conjCoord D Q.1, star Q.2))) P := by sorry
