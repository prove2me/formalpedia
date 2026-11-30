-- Prove2me | Theorems.hex_8b.hex_0a.Thm_Kyprianou_Ch06_geometricMercatorCharacterIdentity
-- name    : Kyprianou.Ch06.geometricMercatorCharacterIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:17:12.310975+00:00
-- url     : https://prove2.me/theorems/8b0a4faa-3852-551d-bf5a-240ac6495ccc
-- title:
--   Geometric Mercator character identity
-- statement:
--   The Mercator expansion for the geometric transform holds for every complex argument of modulus at most one and parameter p strictly between zero and one.
-- source:
--   Kyprianou (2006), Exercise 6.9(i), solution p. 334

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
open Complex
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem geometricMercatorCharacterIdentity (p : Real) (hp : 0 < p ∧ p < 1) (z : Complex) (hz : ‖z‖ ≤ 1) :
    let q : Real := 1-p
    Complex.exp (-(∑' n : Nat,
      ((q ^ (n+1) / (n+1 : Real) : Real) : Complex) * (1-z^(n+1)))) =
      (p : Complex)/(1-(q : Complex)*z) := by
  sorry
end Kyprianou.Ch06
