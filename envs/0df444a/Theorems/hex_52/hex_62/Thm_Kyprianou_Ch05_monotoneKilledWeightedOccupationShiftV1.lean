-- Prove2me | Theorems.hex_52.hex_62.Thm_Kyprianou_Ch05_monotoneKilledWeightedOccupationShiftV1
-- name    : Kyprianou.Ch05.monotoneKilledWeightedOccupationShiftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T21:26:41.861886+00:00
-- url     : https://prove2.me/theorems/526263eb-d08e-4856-a785-7ec69ca5e3a2
-- title:
--   Deterministic killed weighted occupation after the strict clock
-- statement:
--   The weighted occupation of a monotone path strictly above a nonnegative level and before its killing horizon equals the elapsed-time integral beyond the unkilled strict clock, with zero contribution when that clock reaches or exceeds killing. The boundary singleton has zero Lebesgue measure and translation preserves volume.
-- source:
--   Kyprianou (2006), Exercises 5.5 and 5.8, deterministic occupation shift

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Classical

theorem Kyprianou.Ch05.monotoneKilledWeightedOccupationShiftV1
    (f : NNReal → ℝ) (hm : Monotone f) (x : ℝ) (hx : 0 ≤ x) (hz : f 0 = 0)
    (T e : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) ''
      {t : NNReal | 0 < t ∧ x < f t}))
    (g : ℝ → ENNReal) :
    (∫⁻ t in Ici (0 : ℝ), if x < f t.toNNReal ∧
        (t.toNNReal : ENNReal) < e then g t else 0 ∂volume) =
      if T < e then ∫⁻ r in Ioi (0 : ℝ),
        if ((T.toNNReal + r.toNNReal : NNReal) : ENNReal) < e
        then g (T.toReal + r) else 0 ∂volume else 0 := by sorry
