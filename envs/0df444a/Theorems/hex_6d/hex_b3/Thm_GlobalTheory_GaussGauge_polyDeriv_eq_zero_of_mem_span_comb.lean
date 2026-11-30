-- Prove2me | Theorems.hex_6d.hex_b3.Thm_GlobalTheory_GaussGauge_polyDeriv_eq_zero_of_mem_span_comb
-- name    : GlobalTheory.GaussGauge.polyDeriv_eq_zero_of_mem_span_comb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:49:31.099635+00:00
-- url     : https://prove2.me/theorems/6db37751-16f5-5029-8271-9132d08d72de
-- title:
--   Gauss Gauge: poly Deriv eq zero of mem span comb
-- statement:
--   The Gauss Gauge construction uses the poly Deriv eq zero of mem span comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L322-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L322-L341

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
open GlobalTheory.Harm
variable {T κ : Type*} {p q : ℕ} [Fintype T] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.GaussGauge.polyDeriv_eq_zero_of_mem_span_comb {σ ι α : Type*} [Fintype σ] [Fintype α] (v : α → ℂ)
    (l : ι → α → σ) (u : σ → W) {G : W → ℂ} (hG : AnalyticAt ℂ G 0)
    (hv : ∀ k, ∀ᶠ w in 𝓝 (0 : W), fderiv ℂ G w (∑ a, v a • u (l k a)) = 0) {P : MvPolynomial σ ℂ}
    (hP : P ∈ Ideal.span
      (Set.range fun k => ∑ a, v a • (MvPolynomial.X (l k a) : MvPolynomial σ ℂ))) :
    polyDeriv P u G 0 = 0 := by sorry
