-- Prove2me | Theorems.hex_95.hex_20.Thm_ProjectiveCayleyBacharachRicci_kd_sos_specific_eigenvalues
-- name    : ProjectiveCayleyBacharachRicci.kd_sos_specific_eigenvalues
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:01:36.239211+00:00
-- url     : https://prove2.me/theorems/95209d33-c4ba-558f-b0d1-88e197f611e3
-- title:
--   Kd sos specific eigenvalues: Theorem 14 (Arithmetic Verification of `lambda_perp(d)` for `d = 3, 4, 5, 6`):
-- statement:
--   Theorem 14 (Arithmetic Verification of `lambda_perp(d)` for `d = 3, 4, 5, 6`):
--       Checks `(d^3 - d^2 + 4d - 1)/(d(d+2)^2)` equals `29/75`, `7/16`, `17/35`, and `203/384`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.kd_sos_specific_eigenvalues` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L239-L246

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.kd_sos_specific_eigenvalues :
    (3^3 - 3^2 + 4*3 - 1 : Int) = 29 ∧ 3 * 5^2 = 75 ∧
    (4^3 - 4^2 + 4*4 - 1 : Int) * 16 = 7 * (4 * 6^2) ∧
    (5^3 - 5^2 + 4*5 - 1 : Int) * 35 = 17 * (5 * 7^2) ∧
    (6^3 - 6^2 + 4*6 - 1 : Int) = 203 ∧ 6 * 8^2 = 384 := by sorry
