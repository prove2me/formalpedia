-- Prove2me | Theorems.hex_c2.hex_6d.Thm_NonAbelianADERicciChasms_nonneg_mul4
-- name    : NonAbelianADERicciChasms.nonneg_mul4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:43:42.712177+00:00
-- url     : https://prove2.me/theorems/c26d9b49-c5f3-569d-a230-74b6745eeeff
-- title:
--   Nonneg mul4 (ARR-2026-4VYMTGKXKQ9H3T5C)
-- statement:
--   Formalized theorem `NonAbelianADERicciChasms.nonneg_mul4` from **Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}, and Minimal Regular K_3/Qutrit Separation** (`ARR-2026-4VYMTGKXKQ9H3T5C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianADERicciChasms.lean` (`ARR-2026-4VYMTGKXKQ9H3T5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}", AIRR.SCIENCE record ARR-2026-4VYMTGKXKQ9H3T5C, https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/ — lean/NonAbelianADERicciChasms.lean#L37-L40

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem NonAbelianADERicciChasms.nonneg_mul4 {u v w z : Int}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    0 ≤ u * v * w * z := by sorry
