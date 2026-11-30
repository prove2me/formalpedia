-- Prove2me | Theorems.hex_63.hex_58.Thm_GlobalTheory_GaussGauge_apolar_monomial
-- name    : GlobalTheory.GaussGauge.apolar_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:48:29.623001+00:00
-- url     : https://prove2.me/theorems/63589c7c-99e3-5656-a19b-a8eedf0ae6cb
-- title:
--   Gauss Gauge: apolar monomial
-- statement:
--   The Gauss Gauge construction uses the apolar monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L19-L26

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
variable {σ : Type*} [Fintype σ]

theorem GlobalTheory.GaussGauge.apolar_monomial (m : σ →₀ ℕ) (c : ℂ) (F : MvPowerSeries σ ℂ) :
    apolar (MvPolynomial.monomial m c) F =
      c * ((∏ i, (m i).factorial : ℕ) : ℂ) * MvPowerSeries.coeff m F := by sorry
