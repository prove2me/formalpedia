-- Prove2me | Theorems.hex_59.hex_30.Thm_LoeffenRenaud2010_Bridges_monotone_primitive_compensated_sign
-- name    : LoeffenRenaud2010.Bridges.monotone_primitive_compensated_sign
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:09:36.01151+00:00
-- url     : https://prove2.me/theorems/5930068d-d6b8-52d0-86a5-e46dc9c03413
-- title:
--   The first primitive has nonnegative compensated and nonpositive uncompensated jump terms
-- statement:
--   Monotonicity bounds the primitive increment by the right endpoint derivative for small jumps, while nonnegativity controls the large jumps.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.monotone_primitive_compensated_sign (W : ℝ → ℝ) (hWi : ∀ a b, IntervalIntegrable W volume a b)
    (hW0 : ∀ u, 0 ≤ W u) (hWm : Monotone W) (x y : ℝ) (hy : y < 0) :
    let I := fun z => ∫ t in (0 : ℝ)..z, W t
    let K := I (x+y)-I x-W x*y*((Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y)
    (y ≤ -1 → K ≤ 0) ∧ (-1 < y → 0 ≤ K) := by
  sorry
