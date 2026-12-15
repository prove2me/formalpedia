-- Prove2me | Theorems.hex_ca.hex_a5.Thm_ElliottHalberstam_many_exceptional_of_not_ehLevel
-- name    : ElliottHalberstam.many_exceptional_of_not_ehLevel
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:05.268862+00:00
-- url     : https://prove2.me/theorems/caa59c3a-dec0-53d1-9b73-f4223301c73f
-- title:
--   Failure forces arbitrarily large clusters of exceptional moduli
-- statement:
--   Failure forces arbitrarily large clusters of exceptional moduli. The exponent A is fixed before the size threshold N and multiplier K.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Level05005.lean#L137-L166

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.many_exceptional_of_not_ehLevel {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ ≤ 1)
    (hf : ¬ EHLevel θ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, ∀ K > (0 : ℝ), ∃ x : ℕ, N < x ∧ 2 < x ∧
      K * (x : ℝ) ^ σ / Real.log x ^ (A + 1) < ((exceptionalModuli σ θ A x).card : ℝ) := by sorry
