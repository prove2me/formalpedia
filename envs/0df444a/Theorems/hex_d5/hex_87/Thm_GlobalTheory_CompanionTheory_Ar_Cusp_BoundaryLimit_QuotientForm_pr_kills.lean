-- Prove2me | Theorems.hex_d5.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_pr_kills
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm.pr_kills
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:22:33.964458+00:00
-- url     : https://prove2.me/theorems/d5878c10-a851-55cb-a4f5-6a2ed134beed
-- title:
--   Quotient Form: pr kills
-- statement:
--   The Quotient Form construction uses the pr kills property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartQContinuousAtAndLocalSolution.lean#L204-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartQContinuousAtAndLocalSolution.lean#L204-L217

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_be.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIntPreimageOfOrthogonalKernelStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_f4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQContinuousAtAndLocalSolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
local notation "κ[" R "]" => Matrix.map R (fun x : ℝ => (x : ℂ))
variable {g a : ℕ} {B : Fin a → Matrix (Fin g) (Fin g) ℤ} {Pr : Matrix (Fin g) (Fin g) ℝ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm.pr_kills (hB : ∀ j, ((B j).map (fun x : ℤ => (x : ℝ))).PosSemidef)
    (hK : IsKerProj (∑ j, B j) Pr) (u : Fin g → ℤ)
    (hu : ∀ v : Fin g → ℤ, (∑ j, B j) *ᵥ v = 0 → u ⬝ᵥ v = 0) :
    Pr *ᵥ (fun k => (u k : ℝ)) = 0 := by sorry
