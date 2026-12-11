-- Prove2me | Theorems.hex_c0.hex_41.Thm_NonAbelianADERicciChasms_su2_two_axis_det_zero
-- name    : NonAbelianADERicciChasms.su2_two_axis_det_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:44:03.089907+00:00
-- url     : https://prove2.me/theorems/c041c4c0-c9e1-5c96-a1b4-caec4f1ff6e2
-- title:
--   Su2 two axis det zero: Exact vanishing of det(c1 * u u^T + c2 * v v^T) for ANY two vectors u, v in Z^3
-- statement:
--   Exact vanishing of det(c1 * u u^T + c2 * v v^T) for ANY two vectors u, v in Z^3
--       and arbitrary weights c1, c2: every 2-axis SU(2) moment matrix has mu_3 = 0 (w_3 = 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianADERicciChasms.su2_two_axis_det_zero` from `lean/NonAbelianADERicciChasms.lean` (`ARR-2026-4VYMTGKXKQ9H3T5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}", AIRR.SCIENCE record ARR-2026-4VYMTGKXKQ9H3T5C, https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/ — lean/NonAbelianADERicciChasms.lean#L55-L68

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem NonAbelianADERicciChasms.su2_two_axis_det_zero (c1 c2 u1 u2 u3 v1 v2 v3 : Int) :
    let m11 := c1 * u1 * u1 + c2 * v1 * v1
    let m12 := c1 * u1 * u2 + c2 * v1 * v2
    let m13 := c1 * u1 * u3 + c2 * v1 * v3
    let m22 := c1 * u2 * u2 + c2 * v2 * v2
    let m23 := c1 * u2 * u3 + c2 * v2 * v3
    let m33 := c1 * u3 * u3 + c2 * v3 * v3
    m11 * (m22 * m33 - m23 * m23)
      - m12 * (m12 * m33 - m23 * m13)
      + m13 * (m12 * m23 - m22 * m13) = 0 := by sorry
