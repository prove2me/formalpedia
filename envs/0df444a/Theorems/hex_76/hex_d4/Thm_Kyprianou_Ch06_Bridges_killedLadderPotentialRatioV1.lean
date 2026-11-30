-- Prove2me | Theorems.hex_76.hex_d4.Thm_Kyprianou_Ch06_Bridges_killedLadderPotentialRatioV1
-- name    : Kyprianou.Ch06.Bridges.killedLadderPotentialRatioV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:58:39.931654+00:00
-- url     : https://prove2.me/theorems/76d4591c-7a84-5a1e-a0a1-db7e3789fcb1
-- title:
--   Complex killed ladder potential integral
-- statement:
--   For a complex exponent with strictly positive real part, integrating its negative exponential over positive time and multiplying by the killing coefficient gives the ratio of the killing coefficient to the exponent.
-- source:
--   Kyprianou (2006), Theorem 6.16(ii)

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Set
set_option autoImplicit false

/-- The complex exponential potential of a killed ladder process. -/
theorem Kyprianou.Ch06.Bridges.killedLadderPotentialRatioV1 (killing exponent : Complex) (hExponent : 0 < exponent.re) :
    killing * (∫ s in Ioi (0 : Real), Complex.exp (-(s : Complex) * exponent)) =
      killing / exponent := by
  sorry
