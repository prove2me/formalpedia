-- Prove2me | Theorems.hex_d7.hex_55.Thm_GlobalTheory_GaussGauge_polyDeriv_eq_zero_x_dir
-- name    : GlobalTheory.GaussGauge.polyDeriv_eq_zero_x_dir
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:06:30.064192+00:00
-- url     : https://prove2.me/theorems/d755aec7-98e1-58c2-a1df-914c6feb78d3
-- title:
--   Gauss Gauge: poly Deriv eq zero x dir
-- statement:
--   The Gauss Gauge construction uses the poly Deriv eq zero x dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L373-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L373-L380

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

theorem GlobalTheory.GaussGauge.polyDeriv_eq_zero_x_dir {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
    {P : Poly ℂ T p q κ} (hP : P ∈ minorSpan κ c c') {t : T} {i : Fin p} (hi : i.val + 1 = p)
    (hc : 1 ≤ c t i) {v : Fin p → ℂ} (hv0 : v ≠ 0) (u : Var T p q κ → W) {G : W → ℂ}
    (hG : AnalyticAt ℂ G 0)
    (hinv : ∀ k (w : W) (s : ℂ), G (w + s • ∑ a, v a • u (xVar t a k)) = G w) :
    polyDeriv P u G 0 = 0 := by sorry
