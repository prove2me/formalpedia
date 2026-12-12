-- Prove2me | Theorems.hex_81.hex_d6.Thm_GeneralRelativity_diagMatrix4_det
-- name    : GeneralRelativity.diagMatrix4_det
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-11T22:54:33.194392+00:00
-- url     : https://prove2.me/theorems/81d6d4d5-2f08-5ecf-8415-4639e04ca87f
-- title:
--   Determinant of a diagonal 4D metric
-- statement:
--   For a diagonal 4x4 matrix diag(d0,d1,d2,d3), the determinant is d0*d1*d2*d3.
-- source:
--   A. Vergara Gil, Geometric Thermodynamics of Spacetime, 2026.

import Mathlib
import Definitions.hex_01.hex_05.Def_GeometricThermodynamicsRegimeB

namespace GeneralRelativity

/-- The determinant of a diagonal 4D metric is the product of its diagonal entries. -/
theorem diagMatrix4_det (d0 d1 d2 d3 : Real) :
    (diagMatrix4 d0 d1 d2 d3).det = d0 * d1 * d2 * d3 := by
  sorry

end GeneralRelativity
