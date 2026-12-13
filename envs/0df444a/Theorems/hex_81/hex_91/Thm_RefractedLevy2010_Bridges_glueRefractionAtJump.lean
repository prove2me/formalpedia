-- Prove2me | Theorems.hex_81.hex_91.Thm_RefractedLevy2010_Bridges_glueRefractionAtJump
-- name    : RefractedLevy2010.Bridges.glueRefractionAtJump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:50:39.527935+00:00
-- url     : https://prove2.me/theorems/81913a96-b766-57f3-b090-f5b3b144de14
-- title:
--   Glue refraction integral equations across a jump time
-- statement:
--   The jump time itself has zero time occupation. Add the adjacent integrals and carry forward the accumulated correction to obtain a single solution.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set

theorem RefractedLevy2010.Bridges.glueRefractionAtJump (F u v : ℝ → ℝ) (δ a b : ℝ) (ha : 0 ≤ a)
    (hu : Measurable u) (hv : Measurable v)
    (hEarly : ∀ t ∈ Ico (0 : ℝ) a, u t = F t - δ *
      ∫ s in (0 : ℝ)..t, if b < u s then (1 : ℝ) else 0)
    (hLate : ∀ t ≥ a, v t = F t - δ *
      ((∫ s in (0 : ℝ)..a, if b < u s then (1 : ℝ) else 0) +
       ∫ s in a..t, if b < v s then (1 : ℝ) else 0)) :
    let w : ℝ → ℝ := fun t => if t < a then u t else v t
    Measurable w ∧ ∀ t ≥ 0, w t = F t - δ *
      ∫ s in (0 : ℝ)..t, if b < w s then (1 : ℝ) else 0  := by sorry
