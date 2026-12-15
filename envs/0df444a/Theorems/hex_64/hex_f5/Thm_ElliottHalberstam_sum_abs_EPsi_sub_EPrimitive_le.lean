-- Prove2me | Theorems.hex_64.hex_f5.Thm_ElliottHalberstam_sum_abs_EPsi_sub_EPrimitive_le
-- name    : ElliottHalberstam.sum_abs_EPsi_sub_EPrimitive_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:49.953724+00:00
-- url     : https://prove2.me/theorems/64f56bfc-7669-54db-9365-94c53d322212
-- title:
--   Summed cost of passing to primitive characters is O(Q log² x)
-- statement:
--   Linear dependence on Q, up to logarithms, instead of Q² log x.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/PrimitiveCancellation.lean#L101-L121

import Mathlib
import Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.sum_abs_EPsi_sub_EPrimitive_le {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    ∑ q ∈ Icc 1 Q, |EPsi x q - EPrimitive x q| ≤ 3 * Real.log x ^ 2 * Q := by sorry
