-- Prove2me | Theorems.hex_c6.hex_02.Thm_ProjectiveCayleyBacharachRicci_kd_sos_eigenvalue_gap_all_d
-- name    : ProjectiveCayleyBacharachRicci.kd_sos_eigenvalue_gap_all_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:01:30.145982+00:00
-- url     : https://prove2.me/theorems/c6024a6c-0f72-5d73-b79a-cdeb3bf793ed
-- title:
--   Kd sos eigenvalue gap all d: Theorem 13 (Exact `K_d` Edge-Symmetric SOS Eigenvalue Gap for ALL `d >= 2`):
-- statement:
--   Theorem 13 (Exact `K_d` Edge-Symmetric SOS Eigenvalue Gap for ALL `d >= 2`):
--       The cleared-denominator difference between `lambda_rad = d/(d+2)` and
--       `lambda_perp = (d^3 - d^2 + 4d - 1)/(d(d+2)^2)` equals `(3d - 1)(d - 1) > 0` for all `d >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.kd_sos_eigenvalue_gap_all_d` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L229-L237

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.kd_sos_eigenvalue_gap_all_d (d : Int) (hd : 2 ≤ d) :
    d * d * (d + 2) - (d * d * d - d * d + 4 * d - 1) = (3 * d - 1) * (d - 1) ∧
    0 < (3 * d - 1) * (d - 1) := by sorry
