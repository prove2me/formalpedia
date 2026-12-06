-- Prove2me | Theorems.hex_8d.hex_0e.Thm_Kyprianou_Ch09_AppellLane_rawFiniteSupObserver
-- name    : Kyprianou.Ch09.AppellLane.rawFiniteSupObserver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:37:49.1811+00:00
-- url     : https://prove2.me/theorems/8d0ee762-63e1-5a25-942f-1636aa8ab6c0
-- title:
--   Measurable finite running supremum
-- statement:
--   There is a single measurable real-valued observer $G(f,t)$ on the product of the raw real path space and the extended nonnegative time line. For every path $f$ starting at zero, right-continuous at every time, and bounded above on each finite interval, and every finite $t$, it satisfies $$G(f,t)=\sup_{0\leq s\leq t} f(s).$$ No value at the infinite time is prescribed.
-- source:
--   Kyprianou (2006), Chapter 9, Lemma 9.9 (supporting lemma).

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Theorems.hex_97.hex_0a.Thm_Kyprianou_Ch08_StageB_rawPathInclusiveDepthObservable
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal

/-- A measurable raw-path observable for finite running upper suprema. -/

theorem Kyprianou.Ch09.AppellLane.rawFiniteSupObserver :
    ∃ G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ, Measurable G ∧
      ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
        ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t) := by sorry
