-- Prove2me | Theorems.hex_60.hex_ba.Thm_GlobalTheory_T_rayClassFamily_psi_with_exceptional_zero
-- name    : GlobalTheory.T.rayClassFamily_psi_with_exceptional_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:47:31.212699+00:00
-- url     : https://prove2.me/theorems/60ba0c84-e1cf-5f54-8f04-90251c34d57a
-- title:
--   T: ray Class Family psi with exceptional zero
-- statement:
--   The T construction uses the ray Class Family psi with exceptional zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyPsiWithExceptionalZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyPsiWithExceptionalZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_46.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZero
import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rayClassFamily_psi_with_exceptional_zero : ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 / 20 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (𝓕 : LFam) (χ : AddChar 𝓕.G ℂ) (Z : Finset ℝ) (u : ℝ), 𝓕.ExcZ χ c₀ Z → 2 ≤ u → Real.log 𝓕.B ≤ Real.sqrt (Real.log u) → ‖𝓕.psi χ u - (if χ = 1 then (u : ℂ) else 0) + ∑ β ∈ Z, (u : ℂ) ^ (β : ℂ) / (β : ℂ)‖ ≤ C * u * Real.exp (-c * Real.sqrt (Real.log u)) := by sorry
