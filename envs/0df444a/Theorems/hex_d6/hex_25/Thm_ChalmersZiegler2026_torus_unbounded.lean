-- Prove2me | Theorems.hex_d6.hex_25.Thm_ChalmersZiegler2026_torus_unbounded
-- name    : ChalmersZiegler2026.torus_unbounded
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:26:24.998737+00:00
-- url     : https://prove2.me/theorems/d62516a2-0869-53dd-a4bc-5037c03188b7
-- title:
--   Corollary 1.2: the torus equilateral number is not O(d)
-- statement:
--   For every real M there are d > 0 and a torus equilateral set B in (R/Z)^d, for the sum of cyclic distances, with more than M d points.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Corollary 1.2 (cor:torus)

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem torus_unbounded : ∀ M : ℝ, ∃ d : ℕ, 0 < d ∧ ∃ B : Finset (Fin d → UnitAddCircle),
    IsTorusEquilateral B ∧ M * d < B.card := by
  sorry

end ChalmersZiegler2026
