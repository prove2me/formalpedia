-- Prove2me | Theorems.hex_73.hex_5b.Thm_Kyprianou_Ch08_StageB_killedIntervalUpperOccupation
-- name    : Kyprianou.Ch08.StageB.killedIntervalUpperOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:52:40.070968+00:00
-- url     : https://prove2.me/theorems/735be06c-b80f-5fcf-a1c0-619198f54a4a
-- title:
--   Upper-band occupation in an ordinary killed interval
-- statement:
--   Integrating ordinary killed interval density over reserves above a-y gives the difference of two explicit scale primitives.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.killedIntervalUpperOccupation (W : ℝ → ℝ) (hW : Monotone W) (h0 : ∀ z < 0, W z = 0)
    (a x y d : ℝ) (hx : 0 ≤ x) (_hxa : x ≤ a) (hy : 0 ≤ y) (hya : y ≤ a) (hd : 0 ≤ d)
    (hD : ∀ t ∈ Icc (0 : ℝ) (a+d), 0 ≤
      W (a-x) * W (a+d-t) / W (a+d) - W (a-x-t)) :
    let J := fun z : ℝ => ∫ t in (0 : ℝ)..z, W t
    let V := (volume.restrict (Icc (0 : ℝ) (a+d))).withDensity
      (fun t => ENNReal.ofReal (W (a-x) * W (a+d-t) / W (a+d) - W (a-x-t)))
    V (Ici (a-y)) = ENNReal.ofReal (W (a-x) * J (y+d) / W (a+d) - J (max (y-x) 0)) := by sorry
