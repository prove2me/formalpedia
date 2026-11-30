-- Prove2me | Theorems.hex_53.hex_54.Thm_GlobalTheory_GaussGauge_sum_balCoeff_smul
-- name    : GlobalTheory.GaussGauge.sum_balCoeff_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:09.512031+00:00
-- url     : https://prove2.me/theorems/5354f9d5-e791-49a3-87ec-62d83859c72b
-- title:
--   Gauss Gauge: sum bal Coeff smul
-- statement:
--   The Gauss Gauge construction uses the sum bal Coeff smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L196-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L196-L203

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

theorem GlobalTheory.GaussGauge.sum_balCoeff_smul [DecidableEq T] [DecidableEq κ] {M : Type*} [AddCommMonoid M]
    [Module ℂ M] (γ : T → Fin p → Fin q → ℂ) (f : Var T p q κ → Var T p q κ → M) :
    ∑ s, ∑ s', balCoeff γ s s' • f s s' =
      ∑ t, ∑ a, ∑ b, ∑ k, γ t a b • f (xVar t a k) (yVar t b k) := by sorry
