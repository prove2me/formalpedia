-- Prove2me | Theorems.hex_70.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_logBound_inv_bounds
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.logBound_inv_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:59:16.495416+00:00
-- url     : https://prove2.me/theorems/70ea0a68-e4a7-4293-897a-fcbd90a79124
-- title:
--   Cusp: log Bound inv bounds
-- statement:
--   The Cusp construction uses the log Bound inv bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogBoundEventuallyBounds.lean#L81-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogBoundEventuallyBounds.lean#L81-L124

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_fa.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodMatrixLocalTrivialization
import Definitions.hex_b4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SubframeDetLogGrowth
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PAnalyticDerivBound
import Definitions.hex_00.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PGramEntryDeriv
import Definitions.hex_f5.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PInvEntryBound
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundEventuallyBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
open GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder

theorem GlobalTheory.CompanionTheory.Ar.Cusp.logBound_inv_bounds {g m : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ) (F : Matrix (Fin g) (Fin m) ℂ)
    {c D δ K : ℝ} (hc : 0 < c) (hD : 0 < D) (hδ : 0 < δ) (hK : 0 < K)
    (h1 : (Y - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef)
    (h2 : (D • (1 : Matrix (Fin g) (Fin g) ℝ) - Y).PosSemidef)
    (h3 : δ • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ Fᴴ * F)
    (h4 : Fᴴ * F ≤ K • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    (Real.pi * (c⁻¹ * K))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
        (Real.pi • (Fᴴ * ((Y⁻¹).map Complex.ofReal)ᵀ * F))⁻¹ ∧
      (Real.pi • (Fᴴ * ((Y⁻¹).map Complex.ofReal)ᵀ * F))⁻¹ ≤
        (Real.pi * (D⁻¹ * δ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) := by sorry
