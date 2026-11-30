-- Prove2me | Theorems.hex_7b.hex_21.Thm_GlobalTheory_GaussGauge_polyDeriv_exp_mul
-- name    : GlobalTheory.GaussGauge.polyDeriv_exp_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:39:27.611272+00:00
-- url     : https://prove2.me/theorems/7b213559-f575-54f0-a0a6-2e8e09559d4b
-- title:
--   Gauss Gauge: poly Deriv exp mul
-- statement:
--   The Gauss Gauge construction uses the poly Deriv exp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L156-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L156-L163

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.GaussGauge
variable {σ : Type*} [Fintype σ] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.GaussGauge.polyDeriv_exp_mul [DecidableEq σ] (P : MvPolynomial σ ℂ) (β : σ → σ → ℂ)
    (hP : ∑ s, ∑ t, β s t • MvPolynomial.pderiv s (MvPolynomial.pderiv t P) = 0)
    {G : (σ → ℂ) → ℂ} (hG : AnalyticAt ℂ G 0) :
    polyDeriv P (fun i => (Pi.single i 1 : σ → ℂ))
        (fun z => Complex.exp (∑ s, ∑ t, β s t * z s * z t) * G z) 0 =
      polyDeriv P (fun i => (Pi.single i 1 : σ → ℂ)) G 0 := by sorry
