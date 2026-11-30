-- Prove2me | Theorems.hex_56.hex_ad.Thm_Kyprianou_Ch05_WorkerF_escapeFromExponentialBounds
-- name    : Kyprianou.Ch05.WorkerF.escapeFromExponentialBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:01:48.508811+00:00
-- url     : https://prove2.me/theorems/56ad6193-994e-4ff7-8bd7-91825a570314
-- title:
--   escapeFromExponentialBounds
-- statement:
--   Squeeze the complement tail and atom by a vanishing transform.
-- source:
--   Kyprianou (2006), Exercise 5.8, analytic helper

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.escapeFromExponentialBounds
    (L tail atom : ℝ → ℝ) (c : ℝ)
    (hL : Tendsto L atTop (nhds 0))
    (hTail : ∀ᶠ x in atTop, 0 ≤ 1-tail x ∧ 1-tail x ≤ c * L x)
    (hAtom : ∀ᶠ x in atTop, 0 ≤ atom x ∧ atom x ≤ L x) :
    Tendsto tail atTop (nhds 1) ∧ Tendsto atom atTop (nhds 0) := by
  sorry
