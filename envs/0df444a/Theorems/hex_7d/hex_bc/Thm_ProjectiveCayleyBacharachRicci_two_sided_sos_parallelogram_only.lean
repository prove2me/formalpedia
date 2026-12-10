-- Prove2me | Theorems.hex_7d.hex_bc.Thm_ProjectiveCayleyBacharachRicci_two_sided_sos_parallelogram_only
-- name    : ProjectiveCayleyBacharachRicci.two_sided_sos_parallelogram_only
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:01:07.178872+00:00
-- url     : https://prove2.me/theorems/7dbccd26-4653-5998-be35-b00b69019c82
-- title:
--   Two sided sos parallelogram only: Theorem 10 (Exact Parallelogram-Only Classification from Two-Sided SOS Obstructions):
-- statement:
--   Theorem 10 (Exact Parallelogram-Only Classification from Two-Sided SOS Obstructions):
--       For nonzero `a, b`, the four polynomial left-nullspace obstructions
--       `a(a-1)(a+1) = 0`, `b(b-1)(b+1) = 0`, `a(a-1)(a+3b-2) = 0`, `b(b-1)(3a+b-2) = 0`
--       hold simultaneously IF AND ONLY IF `(a, b) in {(1, 1), (-1, 1), (1, -1)}`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.two_sided_sos_parallelogram_only` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L175-L211

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.two_sided_sos_parallelogram_only (a b : Int)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (a * (a - 1) * (a + 1) = 0 ∧
     b * (b - 1) * (b + 1) = 0 ∧
     a * (a - 1) * (a + 3 * b - 2) = 0 ∧
     b * (b - 1) * (3 * a + b - 2) = 0) ↔
    ((a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)) := by sorry
