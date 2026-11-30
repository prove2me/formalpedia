-- Prove2me | Theorems.hex_96.hex_c4.Thm_Kyprianou_Ch05_boundedJumpKernelDifferenceV1
-- name    : Kyprianou.Ch05.boundedJumpKernelDifferenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:34:35.359862+00:00
-- url     : https://prove2.me/theorems/96c43dd6-43ce-4fe9-92e3-f307a9444573
-- title:
--   Uniformly close bounded continuous tests yield a tail-dominated kernel difference
-- statement:
--   Uniformly close bounded continuous tests yield a tail-dominated kernel difference
-- source:
--   Kyprianou (2006), Theorem 5.7; finite-mean tail estimates.

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.boundedJumpKernelDifferenceV1
    (Pi : Measure Real) (y : Real) (hfin : Pi (Ioi y) ≠ ⊤)
    (f g : Real × Real → Real) (hf : Continuous f) (hg : Continuous g)
    (M N η : Real) (hM : ∀ z : Real × Real, |f z| ≤ M)
    (hN : ∀ z : Real × Real, |g z| ≤ N)
    (hclose : ∀ z : Real × Real, |f z - g z| ≤ η) :
    ‖(∫ z in Ioi y, f (z-y,y) ∂Pi) -
      (∫ z in Ioi y, g (z-y,y) ∂Pi)‖ ≤ η * (Pi (Ioi y)).toReal := by sorry
