-- Prove2me | Theorems.hex_51.hex_76.Thm_ElliottHalberstam_primitiveWave_error
-- name    : ElliottHalberstam.primitiveWave_error
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:28.960379+00:00
-- url     : https://prove2.me/theorems/5176c704-948b-5d83-9faa-e0d173533385
-- title:
--   Error of replacing ψ(x; q, a) by its primitive-character wave
-- statement:
--   The principal term and each induction error cost at most the same sum T. There are exactly φ(q) such terms, cancelling the normalisation.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/PrimitiveCancellation.lean#L31-L78

import Mathlib
import Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primitiveWave_error (x : ℝ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    |abs (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) -
      ‖primitiveWave x a‖ / (q.totient : ℝ)| ≤
        (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := by sorry
