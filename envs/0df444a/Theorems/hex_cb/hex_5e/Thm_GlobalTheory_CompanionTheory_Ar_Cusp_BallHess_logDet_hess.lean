-- Prove2me | Theorems.hex_cb.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallHess_logDet_hess
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.logDet_hess
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:08:34.382511+00:00
-- url     : https://prove2.me/theorems/cb5e6732-45c5-522a-99b0-dc425b5270d8
-- title:
--   Ball Hess: log Det hess
-- statement:
--   The Ball Hess construction uses the log Det hess property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L61-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L61-L144

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_f2.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ComplexHessianTransposeIsHermitian
import Definitions.hex_84.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityOfBallPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BallHess
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {m : Type} [Fintype m] [DecidableEq m]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.logDet_hess {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] Matrix m m ℂ)
    (hB : ∀ x, (B x x).IsHermitian) (t : E) (ht : 0 < (1 - B t t).det.re) :
    ContDiffAt ℝ 2 (fun x => Real.log (1 - B x x).det.re) t ∧
    ∀ u v, fderiv ℝ (fderiv ℝ (fun x => Real.log (1 - B x x).det.re)) t u v =
      -(trace ((1 - B t t)⁻¹ * (B t u + B u t) * (1 - B t t)⁻¹ * (B t v + B v t))).re
       - (trace ((1 - B t t)⁻¹ * (B u v + B v u))).re := by sorry
