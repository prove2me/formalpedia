-- Prove2me | Theorems.hex_76.hex_c9.Thm_Kyprianou_Ch06_WorkerA_brownianPassageSymmetricSqrtPair
-- name    : Kyprianou.Ch06.WorkerA.brownianPassageSymmetricSqrtPair
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:19:40.788156+00:00
-- url     : https://prove2.me/theorems/76c90157-d53d-57c4-b4fc-bd58ac95a57f
-- title:
--   Conjugate Brownian passage square roots give the symmetric half-stable exponent
-- statement:
--   The sum of the principal complex square roots at -2i xi and 2i xi equals twice sqrt(abs xi).
-- source:
--   Kyprianou (2006), Exercise 6.1; Brownian passage characteristic exponent.

import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Tactic
open Complex
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.brownianPassageSymmetricSqrtPair (xi : Real) :
    Complex.sqrt ((-2 : Complex)*Complex.I*(xi : Complex)) +
      Complex.sqrt ((-2 : Complex)*Complex.I*((-xi : Real) : Complex)) =
      (2 * Real.sqrt |xi| : Real) := by
  sorry
