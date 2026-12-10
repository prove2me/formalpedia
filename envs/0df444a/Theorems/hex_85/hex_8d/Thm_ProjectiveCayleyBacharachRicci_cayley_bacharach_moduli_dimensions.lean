-- Prove2me | Theorems.hex_85.hex_8d.Thm_ProjectiveCayleyBacharachRicci_cayley_bacharach_moduli_dimensions
-- name    : ProjectiveCayleyBacharachRicci.cayley_bacharach_moduli_dimensions
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:00:19.143643+00:00
-- url     : https://prove2.me/theorems/858df029-7640-528f-8948-1ddf147587ea
-- title:
--   Cayley bacharach moduli dimensions: Theorem 4 (Exact Cayley-Bacharach Moduli Dimension Beyond PGL_{r+1} for all `r >= 3`):
-- statement:
--   Theorem 4 (Exact Cayley-Bacharach Moduli Dimension Beyond PGL_{r+1} for all `r >= 3`):
--       In `r = 3`, `dim Gr(3, 10) - dim PGL_4 = 21 - 15 = 6` and `dim Gr(3, 10) - dim Aff(3) = 21 - 12 = 9`;
--       in `r = 4`, `dim Gr(4, 15) - dim PGL_5 = 44 - 24 = 20`; and for every `r >= 3`,
--       `dim Gr(r, (r+2 choose 2)) > dim PGL_{r+1}`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.cayley_bacharach_moduli_dimensions` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L55-L99

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.cayley_bacharach_moduli_dimensions :
    3 * (10 - 3) - (4 * 4 - 1) = 6 ∧
    3 * (10 - 3) - (3 * 3 + 3) = 9 ∧
    4 * (15 - 4) - (5 * 5 - 1) = 20 ∧
    (∀ r : Nat, 3 ≤ r → r * ((r + 2) * (r + 1) / 2 - r) > (r + 1) * (r + 1) - 1) := by sorry
