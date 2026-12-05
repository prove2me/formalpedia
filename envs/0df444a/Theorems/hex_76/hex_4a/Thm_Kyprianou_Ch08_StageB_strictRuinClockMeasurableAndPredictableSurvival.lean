-- Prove2me | Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
-- name    : Kyprianou.Ch08.StageB.strictRuinClockMeasurableAndPredictableSurvival
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:56:15.678659+00:00
-- url     : https://prove2.me/theorems/764aaa6c-7640-59ba-aeef-7da81e1d4c4d
-- title:
--   Strict ruin is a measurable stopping time with predictable inclusive survival
-- statement:
--   For an adapted right-continuous reserve process, the strict negative entrance time over positive times is a measurable extended stopping time on the right-continuation filtration, and its inclusive survival indicator is predictable.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal Topology
set_option autoImplicit false

/-- The actual positive-time strict lower clock of a right-continuous adapted
    reserve is measurable, is a stopping time in the right-continuation
    filtration, and has a predictable inclusive survival mask. -/

theorem Kyprianou.Ch08.StageB.strictRuinClockMeasurableAndPredictableSurvival {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (hAdapted : Adapted F X)
    (hRight : ∀ (w : Ω) (t : ℝ≥0),
      ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    let τ : Ω → WithTop ℝ≥0 := fun w => sInf {t | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ X u w < 0}
    Measurable τ ∧ IsStoppingTime F.rightCont τ ∧
      MeasurableSet[F.rightCont.predictable]
        {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} := by sorry
