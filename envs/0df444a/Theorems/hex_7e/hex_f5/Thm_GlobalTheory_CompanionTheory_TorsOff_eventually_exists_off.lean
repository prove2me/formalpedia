-- Prove2me | Theorems.hex_7e.hex_f5.Thm_GlobalTheory_CompanionTheory_TorsOff_eventually_exists_off
-- name    : GlobalTheory.CompanionTheory.TorsOff.eventually_exists_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:58:53.345256+00:00
-- url     : https://prove2.me/theorems/7ef51b55-2be6-593e-b5cf-e45bf9f1b3cb
-- title:
--   Tors Off: eventually exists off
-- statement:
--   The Tors Off construction uses the eventually exists off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaZeroDivisorJetBound.lean#L181-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaZeroDivisorJetBound.lean#L181-L210

import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5b.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KernelsMatrix
import Definitions.hex_8e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_AssemblyAnalytic
import Definitions.hex_84.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Assembly
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_1e.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordSiegel
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_8a.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaZeroDivisorJetBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorsOff
variable {n g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {θ : (Fin g → ℂ) → ℂ}
  {L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)}

theorem GlobalTheory.CompanionTheory.TorsOff.eventually_exists_off (hθ : Continuous θ) {w : Fin g → ℂ} (hw : θ w ≠ 0) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ p : Fin n → ℝ,
      (∃ k : Fin n → ℤ, (m : ℝ) • p = fun α => (k α : ℝ)) ∧ θ (L p) ≠ 0 := by sorry
