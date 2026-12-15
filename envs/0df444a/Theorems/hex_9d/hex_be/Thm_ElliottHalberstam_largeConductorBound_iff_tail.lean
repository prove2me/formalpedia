-- Prove2me | Theorems.hex_9d.hex_be.Thm_ElliottHalberstam_largeConductorBound_iff_tail
-- name    : ElliottHalberstam.largeConductorBound_iff_tail
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:42.430648+00:00
-- url     : https://prove2.me/theorems/9dbeb498-b930-5c3a-b06d-35b80902b087
-- title:
--   Large-conductor bound equals its tail above x^σ
-- statement:
--   For `σ < 1/2`, `A > 0`, `B ≥ 0`: `LargeConductorBound θ A B` holds if and only if `LargeConductorTail σ θ A B`, the same bound restricted to moduli above `x^σ`. Bombieri–Vinogradov pays for the moduli up to `x^σ`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/LargeConductor.lean#L248-L275

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.largeConductorBound_iff_tail {σ θ A B : ℝ} (hσ : σ < 1 / 2)
    (hA : 0 < A) (hB : 0 ≤ B) :
    LargeConductorBound θ A B ↔ LargeConductorTail σ θ A B := by sorry
