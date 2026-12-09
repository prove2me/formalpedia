-- Prove2me | Theorems.hex_76.hex_3f.Thm_Noba2021_Bridges_stieltjesLowerPureJumpOnCompact
-- name    : Noba2021.Bridges.stieltjesLowerPureJumpOnCompact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:13:01.340073+00:00
-- url     : https://prove2.me/theorems/763f867e-d470-5b53-895b-7d81d62f0fb9
-- title:
--   A dominated lower cash Stieltjes measure is supported on negative driver jump times
-- statement:
--   Combine Stieltjes cumulative increments and singularity, then use the atomic dominating jump measure.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesLowerPureJumpOnCompact (A B : StieltjesFunction ℝ) (D : Measure ℝ) [IsFiniteMeasure D]
    (T : ℝ) (hT : 0 ≤ T) (hSing : B.measure ⟂ₘ A.measure)
    (hDrop : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
       B t-B s ≤ (D (Ioc s t)).toReal+A t-A s)
    (S : Set ℝ) (hS : S.Countable) (hD : D Sᶜ=0) :
    (B.measure.restrict (Ioc 0 T)) Sᶜ=0 := by sorry
