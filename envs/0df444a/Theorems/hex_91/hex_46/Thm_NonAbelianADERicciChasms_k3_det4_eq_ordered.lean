-- Prove2me | Theorems.hex_91.hex_46.Thm_NonAbelianADERicciChasms_k3_det4_eq_ordered
-- name    : NonAbelianADERicciChasms.k3_det4_eq_ordered
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:45:32.216809+00:00
-- url     : https://prove2.me/theorems/9146dcd5-1aa0-592b-91bc-b648121613f3
-- title:
--   K3 det4 eq ordered (ARR-2026-4VYMTGKXKQ9H3T5C)
-- statement:
--   Formalized theorem `NonAbelianADERicciChasms.k3_det4_eq_ordered` from **Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}, and Minimal Regular K_3/Qutrit Separation** (`ARR-2026-4VYMTGKXKQ9H3T5C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianADERicciChasms.lean` (`ARR-2026-4VYMTGKXKQ9H3T5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}", AIRR.SCIENCE record ARR-2026-4VYMTGKXKQ9H3T5C, https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/ — lean/NonAbelianADERicciChasms.lean#L194-L199

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem NonAbelianADERicciChasms.k3_det4_eq_ordered (a b c : Int) :
    k3_qa2 (c + b + a) (c + b) c * k3_qc2 (c + b + a) (c + b) c
      - k3_qb2 (c + b + a) (c + b) c * k3_qb2 (c + b + a) (c + b) c
    = k3_det4_ordered a b c := by sorry
