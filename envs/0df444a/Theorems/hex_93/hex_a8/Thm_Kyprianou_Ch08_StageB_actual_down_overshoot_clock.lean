-- Prove2me | Theorems.hex_93.hex_a8.Thm_Kyprianou_Ch08_StageB_actual_down_overshoot_clock
-- name    : Kyprianou.Ch08.StageB.actual_down_overshoot_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:53:01.895266+00:00
-- url     : https://prove2.me/theorems/93a8b307-0101-551c-93ca-2bc63473f251
-- title:
--   The actual source lower clock and stopped overshoot
-- statement:
--   On the complete sample space the strict downward clock is a stopping time, its observed value is measurable and cannot be positive on finite downcrossing.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_ca.hex_2f.Thm_Kyprianou_Ch08_StageB_finite_positive_first_contact_in_closure
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- The raw first lower clock is a stopping time on the completed source model;
    its stopped reserve is measurable and nonpositive on finite downcrossings. -/

theorem Kyprianou.Ch08.StageB.actual_down_overshoot_clock (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) (x : ℝ) :
    let τ := tauMinus (shifted D.X x) 0
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let ξ : Ω → ℝ := fun w => x + D.X (r w) w
    (∃ F : Filtration ℝ≥0 m, HasCompletedNaturalFiltration P D F ∧ MeasureTheory.IsStoppingTime F τ) ∧
    Measurable τ ∧ Measurable ξ ∧
    (∀ᵐ w ∂P, τ w ≠ ⊤ → ξ w ≤ 0) ∧ τ = tauMinus D.X (-x) := by sorry
