-- Prove2me | Theorems.hex_58.hex_63.Thm_ProjectiveCayleyBacharachRicci_galois_cb_no_points_at_infinity
-- name    : ProjectiveCayleyBacharachRicci.galois_cb_no_points_at_infinity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T08:00:38.498797+00:00
-- url     : https://prove2.me/theorems/586367b9-7cac-5e87-b590-8d0d2dd5fc61
-- title:
--   Galois cb no points at infinity: Theorem 6 (Exact Universal Bezout Certificate Excluding Points at Infinity for `V_CB`):
-- statement:
--   Theorem 6 (Exact Universal Bezout Certificate Excluding Points at Infinity for `V_CB`):
--       At `w = 0, y = 1`, `vcbF3 = 0` gives `2z = -3x^2 + 2x + 11`, reducing `4*vcbF1 = 0` and
--       `vcbF2 = 0` to `P1(x) = 9x^4 - 12x^3 - 66x^2 + 44x + 113 = 0` and `Q(x) = x^3 - 2x^2 - 3x + 1 = 0`.
--       This polynomial identity over `Int` (hence over `C`) proves `P1` and `Q` have no common complex
--       root, while at `w = 0, y = 0` `vcbF3 = 3x^2` and `vcbF1 = z^2 - x^2` force `x = z = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProjectiveCayleyBacharachRicci.galois_cb_no_points_at_infinity` from `lean/ProjectiveCayleyBacharachRicci.lean` (`ARR-2026-0DH9B5MBAB8R5AY7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups", AIRR.SCIENCE record ARR-2026-0DH9B5MBAB8R5AY7, https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/ — lean/ProjectiveCayleyBacharachRicci.lean#L127-L138

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem ProjectiveCayleyBacharachRicci.galois_cb_no_points_at_infinity (x : Int) :
    (649 * x^2 - 1920 * x + 648) * (9 * x^4 - 12 * x^3 - 66 * x^2 + 44 * x + 113) +
    (-5841 * x^3 + 13386 * x^2 + 23211 * x - 55079) * (x^3 - 2 * x^2 - 3 * x + 1) = 18145 ∧
    (18145 : Int) ≠ 0 := by sorry
