-- Prove2me | Theorems.hex_c7.hex_89.Thm_GlobalTheory_GoodTop_isTopForm_mul_topDens
-- name    : GlobalTheory.GoodTop.isTopForm_mul_topDens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:05:29.617627+00:00
-- url     : https://prove2.me/theorems/c789a6af-f5e7-5dc4-891e-3c0982842aa7
-- title:
--   Good Top: is Top Form mul top Dens
-- statement:
--   The Good Top construction uses the is Top Form mul top Dens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMulTopChernFormIsTopDegree.lean#L13-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMulTopChernFormIsTopDegree.lean#L13-L41

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernDensityFrameIndepChartJacobianFactor
import Definitions.hex_2e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AemeasurableChartOfLocallyContinuousDensityStatement
import Definitions.hex_bc.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPolarisedTopChernCoeffStatement
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopDensityEqPolarisedTopChernStatement
import Definitions.hex_4a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMulTopChernFormIsTopDegree
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.isTopForm_mul_topDens : ∀ {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {m : ℕ} (E : Fr (ratOf X) (fun _ : Unit => m) 0) (O : X.X.Opens) (H : Mat (fun _ : Unit => m) X.Fn → CxPts X.str σ → Mat (fun _ : Unit => m) ℂ), IsMetricOn E O H → ∀ {ρ : CxPts X.str σ → ℝ}, Continuous ρ → IsTopForm (fun c : AlgChart X.str σ X.dim => c.e) (fun c y => ρ y * topDens E H c y) (ptsIn X.str σ O) := by sorry
