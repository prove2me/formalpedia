-- Prove2me | Theorems.hex_76.hex_80.Thm_ElliottHalberstam_abs_EPsi_sub_EPrimitive_le
-- name    : ElliottHalberstam.abs_EPsi_sub_EPrimitive_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:19.77831+00:00
-- url     : https://prove2.me/theorems/76800dae-5319-5adf-bf9e-b82334a7cf78
-- title:
--   E_ψ and E_primitive differ by at most the cost of induction
-- statement:
--   The two maxima differ by at most the cost of induction, even when their maximising residues differ.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/PrimitiveCancellation.lean#L80-L99

import Mathlib
import Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.abs_EPsi_sub_EPrimitive_le (x : ℝ) {q : ℕ} [NeZero q] :
    |EPsi x q - EPrimitive x q| ≤
      (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := by sorry
