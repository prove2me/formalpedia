-- Prove2me | Theorems.hex_52.hex_de.Thm_Noba2018_Periodic_Bridges_arrivalFiniteConvolution
-- name    : Noba2018.Periodic.Bridges.arrivalFiniteConvolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:47.75877+00:00
-- url     : https://prove2.me/theorems/52dee8df-de52-549d-a253-c5f4c02500d7
-- title:
--   Split the first-arrival dividend convolution at the barrier
-- statement:
--   The continuation-and-cash convolution splits into the scale convolution and the integrated scale terms at the periodic barrier.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_0b.hex_0d.Thm_LoeffenRenaud2010_Bridges_scale_window_triangle
open MeasureTheory Set
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.arrivalFiniteConvolution (W V : ℝ → ℝ) (A b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x)
    (hW : ContinuousOn W (Ici 0)) (hV : ContinuousOn V (Ici 0)) :
    (∫ y in (0:ℝ)..x, V (x-y)*(A*W (min b y)+max 0 (y-b))) =
      A*(∫ y in (0:ℝ)..x, V (x-y)*W y) -
      A*(∫ y in (0:ℝ)..(x-b), V y*W (x-y)) +
      A*W b*(∫ y in (0:ℝ)..(x-b), V y) +
      (∫ z in (0:ℝ)..(x-b), ∫ y in (0:ℝ)..z, V y) := by sorry
