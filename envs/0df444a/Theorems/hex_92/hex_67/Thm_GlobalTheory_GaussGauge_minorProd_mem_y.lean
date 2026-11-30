-- Prove2me | Theorems.hex_92.hex_67.Thm_GlobalTheory_GaussGauge_minorProd_mem_y
-- name    : GlobalTheory.GaussGauge.minorProd_mem_y
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:39:46.510032+00:00
-- url     : https://prove2.me/theorems/9267e81b-42d0-5f23-822f-5056c5af6bbd
-- title:
--   Gauss Gauge: minor Prod mem y
-- statement:
--   The Gauss Gauge construction uses the minor Prod mem y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L287-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L287-L299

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

theorem GlobalTheory.GaussGauge.minorProd_mem_y (c : T → Fin p → ℕ) {c' : T → Fin q → ℕ} {t : T} {i : Fin q}
    (hc : 1 ≤ c' t i) {v : Fin q → ℂ} (hv0 : v ≠ 0) (hv : ∀ a, i < a → v a = 0)
    {I : Ideal (Poly ℂ T p q κ)} (hI : ∀ k, ∑ a, v a • MvPolynomial.X (yVar t a k) ∈ I)
    (ε : T → Fin p → κ → ℂ) (φ : T → Fin q → κ → ℂ) : minorProd c c' ε φ ∈ I := by sorry
