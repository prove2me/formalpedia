-- Prove2me | Theorems.hex_85.hex_e7.Thm_Kyprianou_Ch08_StageB_stoppedTimeDeficitAndFuturePathProduct
-- name    : Kyprianou.Ch08.StageB.stoppedTimeDeficitAndFuturePathProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:30:36.407704+00:00
-- url     : https://prove2.me/theorems/85e70593-ac75-5992-94cf-c9ca09da6fc5
-- title:
--   Stopped time and deficit are jointly independent of fresh increments
-- statement:
--   At a finite stopping time of a progressively measurable Lévy process on its completed natural filtration, the stopped physical time and actual deficit have joint product law with the complete future-increment path.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_e7.hex_1b.Thm_Kyprianou_Ch08_StageB_stoppedObservableAndFuturePathProduct
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch03
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- For a progressively measurable Lévy process, the actual finite
    stopping time and observed deficit jointly have product law with
    the full future increment path, on the finite stopping event. -/

theorem Kyprianou.Ch08.StageB.stoppedTimeDeficitAndFuturePathProduct {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hNat : IsCompletedNaturalFiltration P X F)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (hProg : IsStronglyProgressive F X) :
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let μ := P.restrict {w | τ w ≠ ⊤}
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w + t) w - X (r w) w
    μ.map (fun w => ((r w,-X (r w) w),Y w)) =
      (μ.map (fun w => (r w,-X (r w) w))).prod (P.map (fun w t => X t w)) := by sorry
