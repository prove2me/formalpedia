-- Prove2me | Theorems.hex_c8.hex_57.Thm_ElliottHalberstam_primitiveEnergy_tail
-- name    : ElliottHalberstam.primitiveEnergy_tail
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:14.376322+00:00
-- url     : https://prove2.me/theorems/c8577624-4843-5eb0-9ecf-f7924d587d47
-- title:
--   A finite estimate for the weighted primitive tail
-- statement:
--   A finite estimate for the weighted primitive tail.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterDiagonal.lean#L108-L141

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primitiveEnergy_tail {x : ℝ} (hx : 2 < x) {R : ℕ} (hR : 1 ≤ R) (Q : ℕ) :
    ∑ d ∈ Ioc R Q, (d.totient : ℝ)⁻¹ * primitiveEnergy x d ≤
      (Nat.log 2 Q + 1 : ℕ) * ((8 * x / R + 20 * Q) * (x * Real.log x ^ 2)) := by sorry
