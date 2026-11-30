-- Prove2me | Theorems.hex_93.hex_d9.Thm_GlobalTheory_GaussGauge_eventually_fderiv_eq_zero_of_invariant
-- name    : GlobalTheory.GaussGauge.eventually_fderiv_eq_zero_of_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:04:26.373671+00:00
-- url     : https://prove2.me/theorems/93d9b203-f225-5795-9518-e9f3f65e184b
-- title:
--   Gauss Gauge: eventually fderiv eq zero of invariant
-- statement:
--   The Gauss Gauge construction uses the eventually fderiv eq zero of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L176-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L176-L180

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
omit [Fintype σ]

theorem GlobalTheory.GaussGauge.eventually_fderiv_eq_zero_of_invariant {G : W → ℂ} {x : W} (hG : AnalyticAt ℂ G x) {v : W}
    (hv : ∀ (w : W) (s : ℂ), G (w + s • v) = G w) : ∀ᶠ w in 𝓝 x, fderiv ℂ G w v = 0 := by sorry
