-- Prove2me | Theorems.hex_74.hex_d3.Thm_ElliottHalberstam_diagonalRoot_saving
-- name    : ElliottHalberstam.diagonalRoot_saving
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:14.303542+00:00
-- url     : https://prove2.me/theorems/74d31899-f673-5278-9193-eaef9a1c2fda
-- title:
--   The diagonal is negligible at every fixed level below one
-- statement:
--   The diagonal is negligible at every fixed level below one. The choice B = 2A + 7 accounts for the square root and all logarithmic losses.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterDiagonal.lean#L207-L248

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.diagonalRoot_saving {θ A : ℝ} (hθ : θ < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, diagonalRoot x ⌊Real.log x ^ (A + A + 7)⌋₊ q ≤
        C * x / Real.log x ^ A := by sorry
