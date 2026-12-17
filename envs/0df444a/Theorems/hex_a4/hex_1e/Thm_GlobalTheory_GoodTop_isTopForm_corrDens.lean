-- Prove2me | Theorems.hex_a4.hex_1e.Thm_GlobalTheory_GoodTop_isTopForm_corrDens
-- name    : GlobalTheory.GoodTop.isTopForm_corrDens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:08:48.867031+00:00
-- url     : https://prove2.me/theorems/a41eb5cd-6a5c-55ba-9cf8-cda9066e952c
-- title:
--   Good Top: is Top Form corr Dens
-- statement:
--   The Good Top construction uses the is Top Form corr Dens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransgressionCorrectionIsTopDegreeForm.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransgressionCorrectionIsTopDegreeForm.lean#L13-L33

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernDensityFrameIndepChartJacobianFactor
import Definitions.hex_1c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtTransgressionTopCoeffComplexStatement
import Definitions.hex_ae.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionDensityHolomorphicChartEtaleStatement
import Definitions.hex_2e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AemeasurableChartOfLocallyContinuousDensityStatement
import Definitions.hex_6e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionCorrectionIsTopDegreeForm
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

theorem GlobalTheory.GoodTop.isTopForm_corrDens : ∀ {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {m : ℕ} (E : Fr (ratOf X) (fun _ : Unit => m) 0) (O : X.X.Opens) (H H₀ : Mat (fun _ : Unit => m) X.Fn → CxPts X.str σ → Mat (fun _ : Unit => m) ℂ), IsMetricOn E O H → IsMetricOn E ⊤ H₀ → ∀ {ρ : CxPts X.str σ → ℝ}, (∀ y, CInfAt ρ y) → IsTopForm (fun c : AlgChart X.str σ X.dim => c.e) (corrDens E H₀ H ρ) (ptsIn X.str σ O) := by sorry
