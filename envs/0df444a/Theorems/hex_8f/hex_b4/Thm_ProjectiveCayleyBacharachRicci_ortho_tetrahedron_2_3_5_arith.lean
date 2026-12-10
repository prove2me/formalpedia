-- Prove2me | Theorems.hex_8f.hex_b4.Thm_ProjectiveCayleyBacharachRicci_ortho_tetrahedron_2_3_5_arith
-- name    : ProjectiveCayleyBacharachRicci.ortho_tetrahedron_2_3_5_arith
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:01:48.584427+00:00
-- url     : https://prove2.me/theorems/8fb4e865-e318-5bb2-9bc9-3739bf04eb95
-- title:
--   Ortho tetrahedron 2 3 5 arith: Theorem 16 (Arithmetic Benchmark for `{0, 2e_1, 3e_2, 5e_3}` Orthogonal Tetrahedron):
-- statement:
--   Theorem 16 (Arithmetic Benchmark for `{0, 2e_1, 3e_2, 5e_3}` Orthogonal Tetrahedron):
--       Checks `min(2^2, 3^2, 5^2) = 4` and `2 * 4 = 8` (matrix SOS certified in Layer 2 `cert_5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.ortho_tetrahedron_2_3_5_arith` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L256-L260

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.ortho_tetrahedron_2_3_5_arith :
    min (2 * 2 : Nat) (min (3 * 3) (5 * 5)) = 4 ∧ 2 * 4 = 8 := by sorry
