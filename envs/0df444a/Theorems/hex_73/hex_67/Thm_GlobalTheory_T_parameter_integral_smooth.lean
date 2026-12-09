-- Prove2me | Theorems.hex_73.hex_67.Thm_GlobalTheory_T_parameter_integral_smooth
-- name    : GlobalTheory.T.parameter_integral_smooth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:22:12.432017+00:00
-- url     : https://prove2.me/theorems/7367e7a7-9889-5734-8515-059f45a30463
-- title:
--   T: parameter integral smooth
-- statement:
--   The T construction uses the parameter integral smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterIntegralSmoothStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterIntegralSmoothStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterIntegralSmooth
import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_e0.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterIntegralSmoothStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.parameter_integral_smooth : ∀ (d : ℕ) (U' C : Set (Fin d → ℂ)) (K : (Fin d → ℂ) × (Fin d → ℂ) → ℝ) (ψ : (Fin d → ℂ) → ℝ), IsOpen U' → IsCompact C → (∀ z ∈ U', ∀ w, w ∉ C → K (z, w) = 0) → MeasureTheory.IntegrableOn ψ C MeasureTheory.volume → ContDiffOn ℝ ∞ K (U' ×ˢ Set.univ) → ContDiffOn ℝ ∞ (fun z => ∫ w, ψ w * K (z, w)) U' := by sorry
