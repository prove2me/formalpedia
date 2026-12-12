-- Prove2me | Theorems.hex_4c.hex_0a.Thm_CovariantQECGeometry_lncy_choi_block_determinants
-- name    : CovariantQECGeometry.lncy_choi_block_determinants
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:49:52.462701+00:00
-- url     : https://prove2.me/theorems/4c0aea8b-438b-533b-ac90-eef2d9457d75
-- title:
--   Lncy choi block determinants: 17. Exact 2x-cleared determinant identities of the {E_0000, E_+} Choi 2x2 sub-blocks U and V:
-- statement:
--   17. Exact 2x-cleared determinant identities of the {E_0000, E_+} Choi 2x2 sub-blocks U and V:
--       (2*a_{+0})*b_{00} - 2*c_{0+}^2 = 0 (exact rank-1 collapse of V)
--       and (2*a_{00})*b_{+0} - 2*c_{+0}^2 = g^2*(1-g)^4 (i.e., det(U) = g^2*(1-g)^4/2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.lncy_choi_block_determinants` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L370-L382

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.lncy_choi_block_determinants (g : Int) :
    let a00_2 := 1 + (1 - g) ^ 4
    let ap0_2 := g ^ 2 * (1 - g) ^ 2
    let b00 := (1 - g) ^ 2
    let bp0 := g ^ 2
    let c_p0_sq_2 := g ^ 2
    let c_0p_sq_2 := g ^ 2 * (1 - g) ^ 4
    ap0_2 * b00 - c_0p_sq_2 = 0
    ∧ a00_2 * bp0 - c_p0_sq_2 = g ^ 2 * (1 - g) ^ 4 := by sorry
