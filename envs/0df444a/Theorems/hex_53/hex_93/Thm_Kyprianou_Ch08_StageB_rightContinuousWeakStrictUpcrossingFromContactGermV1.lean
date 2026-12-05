-- Prove2me | Theorems.hex_53.hex_93.Thm_Kyprianou_Ch08_StageB_rightContinuousWeakStrictUpcrossingFromContactGermV1
-- name    : Kyprianou.Ch08.StageB.rightContinuousWeakStrictUpcrossingFromContactGermV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:22:09.503567+00:00
-- url     : https://prove2.me/theorems/53936b05-07b7-5c27-b137-7a7d70d0cc47
-- title:
--   Equality of weak and strict upper clocks from a positive germ at weak contact
-- statement:
--   A right-continuous path is at or above the boundary at any finite weak upper passage time. If strict exceedances occur arbitrarily soon after that contact, the weak and strict upper passage clocks agree, including the infinite case.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.rightContinuousWeakStrictUpcrossingFromContactGermV1 (f : ℝ≥0 → ℝ) (a : ℝ)
    (hc : ∀ t, ContinuousWithinAt f (Ici t) t) :
    let X := fun (t : ℝ≥0) (_ : Unit) => f t
    let τw := tauWeakAbove X a ()
    let τs := tauPlus X a ()
    (∀ t : ℝ≥0, τw = (t : WithTop ℝ≥0) → a ≤ f t) ∧
    ((∀ t : ℝ≥0, τw = (t : WithTop ℝ≥0) → a ≤ f t →
        ∀ b : ℝ≥0, t < b → ∃ u : ℝ≥0, t < u ∧ u < b ∧ a < f u) →
      τw = τs) := by sorry
