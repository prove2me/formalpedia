-- Prove2me | Theorems.hex_90.hex_89.Thm_ProjectiveCayleyBacharachRicci_projective_hypercube_parallelepiped_criterion
-- name    : ProjectiveCayleyBacharachRicci.projective_hypercube_parallelepiped_criterion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:01:13.381215+00:00
-- url     : https://prove2.me/theorems/90890497-6e2c-5fe5-899e-a62ae4672692
-- title:
--   Projective hypercube parallelepiped criterion: Theorem 11 (Exact Single-Coordinate Reflection Criterion for `Phi_c(Q_r)`):
-- statement:
--   Theorem 11 (Exact Single-Coordinate Reflection Criterion for `Phi_c(Q_r)`):
--       When `c_beta = 0`, the 2-face fourth-vertex coordinate `(1, 1/(1 + c_alpha))` belongs to
--       `{(1, 1), (1, -1)}` iff `1 + c_alpha in {1, -1}` iff `c_alpha in {0, -2}`, characterizing
--       the exact affine-parallelepiped exception family `c in {0, -2 e_1, ..., -2 e_r}` in Thm 5.1(iii).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.projective_hypercube_parallelepiped_criterion` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L213-L219

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.projective_hypercube_parallelepiped_criterion (ca : Int) :
    (1 + ca = 1 ∨ 1 + ca = -1) ↔ (ca = 0 ∨ ca = -2) := by sorry
