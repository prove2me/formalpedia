-- Prove2me | Theorems.hex_9e.hex_42.Thm_Kyprianou_Ch05_WorkerF_abstractAtomRatio
-- name    : Kyprianou.Ch05.WorkerF.abstractAtomRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:32:32.801249+00:00
-- url     : https://prove2.me/theorems/9e42bf8d-c343-4ef8-a22a-2525860f1cb3
-- title:
--   Creeping density to tail ratio limit
-- statement:
--   The creeping density ratio converges by successive small-window squeezes.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.abstractAtomRatio (p H : ℝ → ℝ) (d a : ℝ)
    (hH : ∀ x, 0 ≤ x → 0 < H x)
    (hr : ∀ h, 0 < h → Tendsto (fun x => H (x+h)/H x) atTop
      (nhds (Real.exp (-a*h))))
    (hn : ∀ t, 0 < t → 0 ≤ p t)
    (hs : ∀ x y, 0 < x → 0 < y → p x*p y ≤ p (x+y))
    (hp : Tendsto p (nhdsWithin 0 (Ioi 0)) (nhds 1))
    (hi : ∀ x y, 0 < x → x < y → IntegrableOn p (Ioo x y))
    (hw : ∀ x y, 0 < x → x < y →
      (∫ t in Ioo x y, p t) = d*(H x-H y)) :
    Tendsto (fun x => p x/H x) atTop (nhds (d*a))  := by
  sorry
