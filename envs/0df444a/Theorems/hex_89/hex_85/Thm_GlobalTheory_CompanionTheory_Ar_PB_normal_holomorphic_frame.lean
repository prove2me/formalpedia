-- Prove2me | Theorems.hex_89.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_PB_normal_holomorphic_frame
-- name    : GlobalTheory.CompanionTheory.Ar.PB.normal_holomorphic_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:12:26.579881+00:00
-- url     : https://prove2.me/theorems/898540c0-e42a-4ae6-a0e7-e41b7065e498
-- title:
--   PB: normal holomorphic frame
-- statement:
--   The PB construction uses the normal holomorphic frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeightedPolynomialHomogeneousCoeffBound.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeightedPolynomialHomogeneousCoeffBound.lean#L10-L11

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_e6.hex_b4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ProjectiveLineNormalFrame
import Definitions.hex_f5.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedPolynomialHomogeneousCoeffBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.normal_holomorphic_frame : ∀ (d : ℕ) (G : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (y₀ : Fin d → ℂ), (G y₀).PosDef → (∀ y, (G y).IsHermitian) → (∀ p q, ContDiffAt ℝ 2 (fun y => G y p q) y₀) → ∃ g : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ, (∀ p q, Differentiable ℂ fun y => g y p q) ∧ IsUnit (g y₀).det ∧ (g y₀)ᴴ * G y₀ * g y₀ = 1 ∧ ∀ p q, fderiv ℝ (fun y => ((g y)ᴴ * G y * g y) p q) y₀ = 0 := by sorry
