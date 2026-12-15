-- Prove2me | Theorems.hex_51.hex_23.Thm_ElliottHalberstam_ordinaryModuli_saving
-- name    : ElliottHalberstam.ordinaryModuli_saving
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:31.486059+00:00
-- url     : https://prove2.me/theorems/5123eeca-2a6b-5ead-8767-36766b579345
-- title:
--   Every nonexceptional modulus is accounted for, uniformly up to θ = 1
-- statement:
--   Every nonexceptional modulus is accounted for, uniformly up to θ = 1.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ExceptionalModuli.lean#L89-L113

import Mathlib
import Definitions.hex_f3.hex_69.Def_EH_ExceptionalModuli

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.ordinaryModuli_saving {σ θ A : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x) :
    ∑ q ∈ primeWindow σ θ x \ exceptionalModuli σ θ A x, E x q ≤
      8 * x / Real.log x ^ A := by sorry
