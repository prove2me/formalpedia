-- Prove2me | Theorems.hex_d3.hex_d4.Thm_GeneralRelativity_entropy_linear
-- name    : GeneralRelativity.entropy_linear
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-11T23:07:11.532178+00:00
-- url     : https://prove2.me/theorems/d3d4884d-7b08-5214-b61f-481d1251fa60
-- title:
--   Linearity of entropy in free energy
-- statement:
--   Entropy S = -F/T is linear in F: S(2F,T) = 2 S(F,T) for T != 0.
-- source:
--   A. Vergara Gil, Geometric Thermodynamics of Spacetime, 2026.

import Mathlib
import Definitions.hex_f5.hex_f0.Def_GeometricThermodynamicsCovariant

namespace GeneralRelativity

/-- Entropy is linear in the free energy: doubling the free energy doubles the entropy (at fixed temperature). -/
theorem entropy_linear (F T : Real) (hT : T ≠ 0) :
    Entropy (2 * F) T = 2 * Entropy F T := by
  sorry

end GeneralRelativity
