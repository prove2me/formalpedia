-- Prove2me | Theorems.hex_56.hex_cb.Thm_bivariateOwnCrossingMarginalAtSelectedTimeSetsV1
-- name    : bivariateOwnCrossingMarginalAtSelectedTimeSetsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:17:08.90752+00:00
-- url     : https://prove2.me/theorems/56cbf2ce-d71c-5f3d-a9f2-41bb29baa066
-- title:
--   Bivariate jump-crossing expression with restricted time coordinates
-- statement:
--   Restrict the ascending potential and the bivariate jump measure by the previous time and the chronological age, respectively, and project to height. The bivariate crossing rectangle for an overshoot exceeding y becomes a scalar renewal integral of the restricted jump tails.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib
import Theorems.hex_13.hex_bd.Thm_Kyprianou_Ch05_exercise54QuadrupleKernelUnfold
open Set Filter MeasureTheory Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

theorem bivariateOwnCrossingMarginalAtSelectedTimeSetsV1
    (U Pi : Measure (ℝ × ℝ))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y)
    (T S : Set ℝ) (hT : MeasurableSet T) (hS : MeasurableSet S) :
    let Ux := (U.restrict (Prod.fst ⁻¹' S)).map Prod.snd
    let Vt := (Pi.restrict (Prod.fst ⁻¹' T)).map Prod.snd
    bivariateQuadrupleKernel U Pi x T S (Icc 0 x) (Ioi y) =
      ∫⁻ h in Icc 0 x, Vt (Ioi (y+x-h)) ∂Ux := by sorry
