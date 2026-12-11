-- Prove2me | Theorems.hex_77.hex_f2.Thm_NonAbelianADERicciChasms_k3_det4_ordered_nonneg
-- name    : NonAbelianADERicciChasms.k3_det4_ordered_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:46:02.468904+00:00
-- url     : https://prove2.me/theorems/77f2fb6e-6239-5d1a-82ea-4f55cf44b753
-- title:
--   K3 det4 ordered nonneg (ARR-2026-4VYMTGKXKQ9H3T5C)
-- statement:
--   Formalized theorem `NonAbelianADERicciChasms.k3_det4_ordered_nonneg` from **Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}, and Minimal Regular K_3/Qutrit Separation** (`ARR-2026-4VYMTGKXKQ9H3T5C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianADERicciChasms.lean` (`ARR-2026-4VYMTGKXKQ9H3T5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Coplanar-Axis Dichotomy in SU(2), Non-Abelian Equivariant Transference, Complete ADE Finite Gauge-Subgroup Curvature Chasms, Exact Complete Curvature of K_{n,n}", AIRR.SCIENCE record ARR-2026-4VYMTGKXKQ9H3T5C, https://airr.science/papers/ARR-2026-4VYMTGKXKQ9H3T5C/ — lean/NonAbelianADERicciChasms.lean#L201-L219

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem NonAbelianADERicciChasms.k3_det4_ordered_nonneg (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ k3_det4_ordered a b c := by sorry
