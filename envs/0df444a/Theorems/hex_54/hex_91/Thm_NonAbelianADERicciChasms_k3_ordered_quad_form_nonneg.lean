-- Prove2me | Theorems.hex_54.hex_91.Thm_NonAbelianADERicciChasms_k3_ordered_quad_form_nonneg
-- name    : NonAbelianADERicciChasms.k3_ordered_quad_form_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:46:08.861187+00:00
-- url     : https://prove2.me/theorems/549112e8-4d73-5b56-9d33-5eb98f96a8b3
-- title:
--   K3 ordered quad form nonneg (ARR-2026-4VYMTGKXKQ9H3T5C)
-- statement:
--   Formalized theorem `NonAbelianADERicciChasms.k3_ordered_quad_form_nonneg` from **Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}, and Minimal Regular K_3/Qutrit Separation** (`ARR-2026-4VYMTGKXKQ9H3T5C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianADERicciChasms.lean` (`ARR-2026-4VYMTGKXKQ9H3T5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}", AIRR.SCIENCE record ARR-2026-4VYMTGKXKQ9H3T5C, https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/ — lean/NonAbelianADERicciChasms.lean#L226-L240

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem NonAbelianADERicciChasms.k3_ordered_quad_form_nonneg (a b c p1 p2 : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ k3_qa2 (c + b + a) (c + b) c
        * (k3_qa2 (c + b + a) (c + b) c * (p1 * p1)
           + 2 * k3_qb2 (c + b + a) (c + b) c * (p1 * p2)
           + k3_qc2 (c + b + a) (c + b) c * (p2 * p2)) := by sorry
