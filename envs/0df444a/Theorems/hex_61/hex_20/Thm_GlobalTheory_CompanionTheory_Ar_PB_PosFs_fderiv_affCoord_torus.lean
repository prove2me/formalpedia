-- Prove2me | Theorems.hex_61.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_PB_PosFs_fderiv_affCoord_torus
-- name    : GlobalTheory.CompanionTheory.Ar.PB.PosFs.fderiv_affCoord_torus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:08:51.737015+00:00
-- url     : https://prove2.me/theorems/612027b2-01cb-529d-ada0-8fdde2a9dc68
-- title:
--   Pos Fs: fderiv aff Coord torus
-- statement:
--   The Pos Fs construction uses the fderiv aff Coord torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionFubiniStudyPositive.lean#L49-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionFubiniStudyPositive.lean#L49-L76

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_ee.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPositiveHermitianLine
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmooth
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.PosFs
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.PosFs.fderiv_affCoord_torus {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {γ : E → (Σ k, ι k) → ℂ} {y : E} (p : (k : K) → ι k) (hγ : DifferentiableAt ℂ γ y)
    (hp : ∀ k, γ y ⟨k, p k⟩ ≠ 0) {w : E} {c : K → ℂ} (hc : fderiv ℂ γ y w = torusSmul c (γ y)) :
    fderiv ℂ (fun y' => affCoord p (γ y')) y w = 0 := by sorry
