-- Prove2me | Theorems.hex_88.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_gramterm
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.gramterm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:13:35.485007+00:00
-- url     : https://prove2.me/theorems/8874d25c-dce5-46f6-9515-3524336ca13a
-- title:
--   Grad Loc: gramterm
-- statement:
--   The Grad Loc construction uses the gramterm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackFourth.lean#L262-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackFourth.lean#L262-L315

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

theorem GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.gramterm : ∀ (N : ℕ) (S : Finset (Fin N)) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (G A : E → Matrix (Fin N) (Fin N) ℂ) (u : E) (b a₀ Cst r : ℝ), 1 ≤ b → 0 < a₀ → 1 ≤ r → (∀ p q, DifferentiableAt ℝ (fun y => G y p q) u) → (∀ p q, DifferentiableAt ℝ (fun y => A y p q) u) → (∀ᶠ y in nhds u, (G y).PosDef ∧ (A y).det ≠ 0) → (((r ^ Cst : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - G u).PosSemidef → (((r ^ Cst : ℝ) : ℂ) • G u - 1).PosSemidef → (∀ p q, ‖fderiv ℝ (fun y => G y p q) u‖ ≤ b * r ^ |Cst| * Real.exp (r / 2)) → (∀ p q, ‖A u p q‖ ≤ b ∧ ‖fderiv ℝ (fun y => A y p q) u‖ ≤ b) → ((A u)ᴴ * A u - (a₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef → DifferentiableAt ℝ (fun y => Real.log ((A y * selM S)ᴴ * G y * (A y * selM S)).det.re) u ∧ ‖fderiv ℝ (fun y => Real.log ((A y * selM S)ᴴ * G y * (A y * selM S)).det.re) u‖ ≤ 3 * (N : ℝ) ^ 4 * b ^ 3 * r ^ (4 * |Cst|) * Real.exp (r / 2) / a₀ := by sorry
