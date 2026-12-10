-- Prove2me | Theorems.hex_a6.hex_71.Thm_ProjectiveCayleyBacharachRicci_projective_quadric_homogenization
-- name    : ProjectiveCayleyBacharachRicci.projective_quadric_homogenization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:59:55.682592+00:00
-- url     : https://prove2.me/theorems/a671b31d-6c5c-51e1-b6c4-10e3ca1c20f5
-- title:
--   Projective quadric homogenization: Theorem 2 (Exact Projective Homogenization Identity):
-- statement:
--   Theorem 2 (Exact Projective Homogenization Identity):
--       Evaluating `F(x_0 - c^T x, x) = q(x) - (x_0 - c^T x) * x_a` shifts the homogeneous
--       quadratic part by `+(c^T x) * x_a` while preserving the exact linear term `-x_0 * x_a`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.projective_quadric_homogenization` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L32-L37

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.projective_quadric_homogenization (q cx xa x0 : Int) :
    q - (x0 - cx) * xa = (q + cx * xa) - x0 * xa := by sorry
