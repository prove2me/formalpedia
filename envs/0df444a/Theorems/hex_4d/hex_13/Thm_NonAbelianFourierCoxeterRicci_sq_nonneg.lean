-- Prove2me | Theorems.hex_4d.hex_13.Thm_NonAbelianFourierCoxeterRicci_sq_nonneg
-- name    : NonAbelianFourierCoxeterRicci.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:54:37.813813+00:00
-- url     : https://prove2.me/theorems/4d132748-4e22-5ebd-b26f-d67ede8c7117
-- title:
--   Sq nonneg (ARR-2026-0Q3GXEYZ2G8W0991)
-- statement:
--   Formalized theorem `NonAbelianFourierCoxeterRicci.sq_nonneg` from **Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Additivity, and the Kleinian SU(2)-SO(3) Dichotomy** (`ARR-2026-0Q3GXEYZ2G8W0991`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L166-L172

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.sq_nonneg (a : Int) : 0 ≤ a * a := by sorry
