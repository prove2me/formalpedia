-- Prove2me | Theorems.hex_cb.hex_9a.Thm_ChalmersZiegler2026_main_theorem
-- name    : ChalmersZiegler2026.main_theorem
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:25:53.955593+00:00
-- url     : https://prove2.me/theorems/cb9a80a2-ee79-5407-aebb-304a9c62407f
-- title:
--   Theorem 1.1: rd + 1 equilateral points in l1^d for every r
-- statement:
--   For every natural number r there are d > 0 and a finite set A in R^d with exactly rd + 1 points, any two distinct points at Manhattan distance 1.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Theorem 1.1 (thm:main)

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem main_theorem : ∀ r : ℕ, ∃ d : ℕ, 0 < d ∧ ∃ A : Finset (Fin d → ℝ),
    A.card = r * d + 1 ∧ IsL1Equilateral A := by
  sorry

end ChalmersZiegler2026
