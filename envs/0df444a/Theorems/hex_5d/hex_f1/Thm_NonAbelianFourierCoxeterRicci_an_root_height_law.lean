-- Prove2me | Theorems.hex_5d.hex_f1.Thm_NonAbelianFourierCoxeterRicci_an_root_height_law
-- name    : NonAbelianFourierCoxeterRicci.an_root_height_law
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:54:14.570129+00:00
-- url     : https://prove2.me/theorems/5df1ecef-5b54-5baa-888e-bb72b769bf9d
-- title:
--   An root height law: Theorem 11 (Exact Type-`A_n` Root-Height Law `(2*ht(alpha) + 1)/3`):
-- statement:
--   Theorem 11 (Exact Type-`A_n` Root-Height Law `(2*ht(alpha) + 1)/3`):
--       In `A_n = S_{n+1}`, a root of height `h >= 1` lies in `p = h - 1` planes of type `A_2`,
--       giving `1 + (2/3)*(h - 1) = (2h + 1)/3 >= 1`, with equality iff `h = 1` (simple root).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.an_root_height_law` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L135-L142

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.an_root_height_law (h : Int) (hh : 1 ≤ h) :
    3 + 2 * (h - 1) = 2 * h + 1 ∧
    3 ≤ 2 * h + 1 ∧
    (2 * h + 1 = 3 ↔ h = 1) := by sorry
