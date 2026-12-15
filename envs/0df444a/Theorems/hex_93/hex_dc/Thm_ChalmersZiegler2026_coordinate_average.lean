-- Prove2me | Theorems.hex_93.hex_dc.Thm_ChalmersZiegler2026_coordinate_average
-- name    : ChalmersZiegler2026.coordinate_average
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:27:39.050308+00:00
-- url     : https://prove2.me/theorems/93dc7bd4-b04b-5fd3-ace6-b77ffff29d81
-- title:
--   Coordinate contributions sum to n(n - 1)
-- statement:
--   For an l1 equilateral set of n points, the sum over coordinates j and ordered pairs of distinct points of |x_j - y_j| equals n(n - 1).
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Introduction (averaging argument)

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem coordinate_average {d : ℕ} (A : Finset (Fin d → ℝ)) (hA : IsL1Equilateral A) :
    ∑ j, ∑ p ∈ A.offDiag, |p.1 j - p.2 j| = (A.card : ℝ) * ((A.card : ℝ) - 1) := by
  sorry

end ChalmersZiegler2026
