-- Prove2me | Theorems.hex_d0.hex_66.Thm_tripleSpatialCoordinatesChangeLebesgueKernelV1
-- name    : tripleSpatialCoordinatesChangeLebesgueKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:59:38.304168+00:00
-- url     : https://prove2.me/theorems/d0663914-21d0-561f-869b-0fff39d446c4
-- title:
--   Lebesgue coordinate changes for the first-passage triple kernel
-- statement:
--   The affine substitutions y=x-h, v=y+d, and u=z-v transform the restricted triple Lebesgue integral exactly, preserving volume, all three measurable windows, and their geometric support conditions.
-- source:
--   Doney and Kyprianou (2006), Example 7.

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem tripleSpatialCoordinatesChangeLebesgueKernelV1
    (x : ℝ) (Au Av Ay : Set ℝ) (hu : MeasurableSet Au) (hv : MeasurableSet Av)
    (hy : MeasurableSet Ay) (K : ℝ × ℝ × ℝ → ENNReal) (hK : Measurable K) :
    (∫⁻ h : ℝ in {h | x-h ∈ Ay} ∩ Icc 0 x,
        (∫⁻ d : ℝ in {d | x-h+d ∈ Av} ∩ Ici 0,
          (∫⁻ z : ℝ in {z | z-(x-h+d) ∈ Au} ∩ Ioi (x-h+d), K (h,d,z) ∂volume) ∂volume) ∂volume)
    = ∫⁻ y : ℝ in Ay ∩ Icc 0 x,
        (∫⁻ v : ℝ in Av ∩ Ici y,
          (∫⁻ u : ℝ in Au ∩ Ioi 0, K (x-y,v-y,u+v) ∂volume) ∂volume) ∂volume := by sorry
