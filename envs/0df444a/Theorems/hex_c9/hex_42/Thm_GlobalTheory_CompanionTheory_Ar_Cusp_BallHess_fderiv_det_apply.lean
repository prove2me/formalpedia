-- Prove2me | Theorems.hex_c9.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallHess_fderiv_det_apply
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.fderiv_det_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:09:10.45817+00:00
-- url     : https://prove2.me/theorems/c9421ec3-291d-51fa-bb69-94744d0e116b
-- title:
--   Ball Hess: fderiv det apply
-- statement:
--   The Ball Hess construction uses the fderiv det apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L51-L59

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.fderiv_det_apply (A X : Matrix m m ℂ) (hA : IsUnit A.det) :
    fderiv ℝ (fun M : Matrix m m ℂ => M.det) A X = A.det * trace (A⁻¹ * X) := by sorry
