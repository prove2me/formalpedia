-- Prove2me | Theorems.hex_5f.hex_44.Thm_ElliottHalberstam_primitiveEnergy_sieve
-- name    : ElliottHalberstam.primitiveEnergy_sieve
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:06.152511+00:00
-- url     : https://prove2.me/theorems/5f44dafa-c302-5a01-9378-c39f711ffc67
-- title:
--   The large sieve applied to the von Mangoldt coefficients
-- statement:
--   The large sieve applied to the von Mangoldt coefficients.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterDiagonal.lean#L43-L73

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primitiveEnergy_sieve {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ Icc 1 Q, (d : ℝ) / d.totient * primitiveEnergy x d ≤
      (8 * x + 5 * (Q : ℝ) ^ 2) * (x * Real.log x ^ 2) := by sorry
