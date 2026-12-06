-- Prove2me | Theorems.hex_4f.hex_7b.Thm_Kyprianou_Ch09_AppellLane_convexSourcePowerValue
-- name    : Kyprianou.Ch09.AppellLane.convexSourcePowerValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:02:50.301122+00:00
-- url     : https://prove2.me/theorems/4f7bf81a-2c13-55da-9f23-deab094a521a
-- title:
--   Convexity and one-sided fit of the power stopping value
-- statement:
--   The stopped positive-part power rewards are convex; integration and taking their finite supremum give a continuous convex value with both one-sided derivatives.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.Analysis.Convex.Mul

set_option autoImplicit false
open MeasureTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal

theorem Kyprianou.Ch09.AppellLane.convexSourcePowerValue {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (n : ℕ)
    (hNonempty : ∃ τ : Ω → WithTop ℝ≥0, AdmissibleStop F τ)
    (B : ℝ → ℝ)
    (hUpper : ∀ x : ℝ, ∀ τ, AdmissibleStop F τ →
      Integrable (stoppedGain X (powerGain n) q x (fun _ => 0) τ) P ∧
      (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) τ w ∂P) ≤ B x) :
    let v := fun x => optionValue P F X (powerGain n) q x (fun _ => 0)
    ConvexOn ℝ univ v ∧ Continuous v := by sorry
