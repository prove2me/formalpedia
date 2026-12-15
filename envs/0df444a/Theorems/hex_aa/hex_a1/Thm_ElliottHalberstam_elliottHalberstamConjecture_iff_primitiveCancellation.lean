-- Prove2me | Theorems.hex_aa.hex_a1.Thm_ElliottHalberstam_elliottHalberstamConjecture_iff_primitiveCancellation
-- name    : ElliottHalberstam.elliottHalberstamConjecture_iff_primitiveCancellation
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:31.002925+00:00
-- url     : https://prove2.me/theorems/aaa1ac0e-0833-5ff3-8f84-e1829bc33894
-- title:
--   The full conjecture is equivalent to the primitive cancellation estimates
-- statement:
--   The full conjecture is equivalent to the primitive cancellation estimates.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/PrimitiveCancellation.lean#L162-L167

import Mathlib
import Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.elliottHalberstamConjecture_iff_primitiveCancellation :
    ElliottHalberstamConjecture ↔ ∀ θ : ℝ, θ < 1 → PrimitiveCancellation θ := by sorry
