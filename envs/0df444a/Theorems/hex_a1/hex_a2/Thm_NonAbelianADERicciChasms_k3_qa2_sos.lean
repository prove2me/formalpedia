-- Prove2me | Theorems.hex_a1.hex_a2.Thm_NonAbelianADERicciChasms_k3_qa2_sos
-- name    : NonAbelianADERicciChasms.k3_qa2_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:45:26.20912+00:00
-- url     : https://prove2.me/theorems/a1a2078e-878d-59fa-87b0-31dbd070304a
-- title:
--   K3 qa2 sos (ARR-2026-4VYMTGKXKQ9H3T5C)
-- statement:
--   Formalized theorem `NonAbelianADERicciChasms.k3_qa2_sos` from **Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}, and Minimal Regular K_3/Qutrit Separation** (`ARR-2026-4VYMTGKXKQ9H3T5C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianADERicciChasms.lean` (`ARR-2026-4VYMTGKXKQ9H3T5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}", AIRR.SCIENCE record ARR-2026-4VYMTGKXKQ9H3T5C, https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/ — lean/NonAbelianADERicciChasms.lean#L154-L161

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem NonAbelianADERicciChasms.k3_qa2_sos (x1 x2 x3 : Int) :
    k3_qa2 x1 x2 x3 =
      16 * ((x1 - x3) * (x1 - x3))
      + 4 * ((x1 - x2) * (x1 - x2))
      + 4 * ((x3 - x2) * (x3 - x2))
      + 18 * (x2 * x2) := by sorry
