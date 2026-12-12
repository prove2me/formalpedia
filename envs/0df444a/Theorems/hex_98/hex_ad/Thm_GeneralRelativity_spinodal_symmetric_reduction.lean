-- Prove2me | Theorems.hex_98.hex_ad.Thm_GeneralRelativity_spinodal_symmetric_reduction
-- name    : GeneralRelativity.spinodal_symmetric_reduction
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-11T22:49:23.838053+00:00
-- url     : https://prove2.me/theorems/98ad756c-6b21-520c-b37c-0c6f805eae82
-- title:
--   Spinodal condition at the symmetric point
-- statement:
--   At the symmetric point q = 0, J = J0, the Hessian is diagonal with entries 2a and K, so the spinodal condition (vanishing determinant) reduces to 2 a K = 0.
-- source:
--   A. Vergara Gil, Geometric Thermodynamics of Spacetime, 2026.

import Mathlib
import Definitions.hex_8e.hex_5e.Def_GeometricThermodynamics

namespace GeneralRelativity

/-- At the symmetric point q = 0, J = J0, the spinodal condition reduces to 2 a K = 0. -/
theorem spinodal_symmetric_reduction (a b c K gamma : Real) :
    spinodal a b c K gamma 0 0 0 ↔ 2 * a * K = 0 := by
  sorry

end GeneralRelativity
