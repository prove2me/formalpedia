-- Prove2me | Theorems.hex_79.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_norm_fderiv_comb
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.norm_fderiv_comb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:12:33.525612+00:00
-- url     : https://prove2.me/theorems/79be95c7-4e86-5490-8770-0448db56d501
-- title:
--   Grad Loc: norm fderiv comb
-- statement:
--   The Grad Loc construction uses the norm fderiv comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackFourth.lean#L419-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackFourth.lean#L419-L438

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.norm_fderiv_comb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (t₁ t₂ t₃ B : E → ℝ) (u : E)
    (T c : ℝ) (h₁ : DifferentiableAt ℝ t₁ u ∧ ‖fderiv ℝ t₁ u‖ ≤ T)
    (h₂ : DifferentiableAt ℝ t₂ u ∧ ‖fderiv ℝ t₂ u‖ ≤ T)
    (h₃ : DifferentiableAt ℝ t₃ u ∧ ‖fderiv ℝ t₃ u‖ ≤ T)
    (h₄ : DifferentiableAt ℝ B u ∧ ‖fderiv ℝ B u‖ ≤ c) :
    ‖fderiv ℝ (fun y => (1 / 2) * (t₁ y + t₂ y + t₃ y) + B y) u‖ ≤ 2 * T + c := by sorry
