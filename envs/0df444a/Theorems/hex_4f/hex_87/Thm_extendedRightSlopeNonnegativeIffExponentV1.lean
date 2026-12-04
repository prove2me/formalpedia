-- Prove2me | Theorems.hex_4f.hex_87.Thm_extendedRightSlopeNonnegativeIffExponentV1
-- name    : extendedRightSlopeNonnegativeIffExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:05:01.817284+00:00
-- url     : https://prove2.me/theorems/4f876f04-5a72-50a2-8c20-24494bbabcc7
-- title:
--   Nonnegative exponent and extended derivative
-- statement:
--   An exponent vanishing at zero with nondecreasing positive secants is nonnegative on the nonnegative half-line if and only if its extended right derivative at zero is nonnegative.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.3

import Mathlib.Topology.Order.WithTop
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem extendedRightSlopeNonnegativeIffExponentV1
    (f : ℝ → ℝ) (d : WithBot ℝ) (h0 : f 0 = 0)
    (hmon : MonotoneOn (fun x : ℝ => f x / x) (Ioi 0))
    (hd : Tendsto (fun theta : ℝ => (((f theta - f 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d)) :
    0 ≤ d ↔ ∀ theta : ℝ, 0 ≤ theta → 0 ≤ f theta := by sorry
