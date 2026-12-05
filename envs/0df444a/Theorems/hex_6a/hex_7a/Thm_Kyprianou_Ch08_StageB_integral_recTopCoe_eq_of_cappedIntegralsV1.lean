-- Prove2me | Theorems.hex_6a.hex_7a.Thm_Kyprianou_Ch08_StageB_integral_recTopCoe_eq_of_cappedIntegralsV1
-- name    : Kyprianou.Ch08.StageB.integral_recTopCoe_eq_of_cappedIntegralsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:24:36.436498+00:00
-- url     : https://prove2.me/theorems/6a7a5df0-1891-5c07-950f-c7d5eb430ac9
-- title:
--   Remove finite caps from the two bounded stopped integrals
-- statement:
--   Remove finite caps from the two bounded stopped integrals.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.integral_recTopCoe_eq_of_cappedIntegralsV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → WithTop ℝ≥0) (f g : ℝ≥0 → Ω → ℝ)
    (hf : ∀ t w, ‖f t w‖ ≤ 1) (hg : ∀ t w, ‖g t w‖ ≤ 1)
    (h : ∀ n : ℕ,
      let E := {w | τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
      let r := fun w => (min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA
      AEStronglyMeasurable (E.indicator (fun w => f (r w) w)) P ∧
      AEStronglyMeasurable (E.indicator (fun w => g (r w) w)) P ∧
      (∫ w, E.indicator (fun w => f (r w) w) w ∂P) =
        ∫ w, E.indicator (fun w => g (r w) w) w ∂P) :
    (∫ w, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => f t w) (τ w) ∂P) =
      ∫ w, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => g t w) (τ w) ∂P := by sorry
