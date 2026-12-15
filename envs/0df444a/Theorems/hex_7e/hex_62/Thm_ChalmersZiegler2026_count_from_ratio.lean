-- Prove2me | Theorems.hex_7e.hex_62.Thm_ChalmersZiegler2026_count_from_ratio
-- name    : ChalmersZiegler2026.count_from_ratio
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:30:26.451083+00:00
-- url     : https://prove2.me/theorems/7e62a533-1623-5188-a3d8-034cec3025bc
-- title:
--   Arithmetic of the proof of Theorem 1.1
-- statement:
--   If d/n <= C d0/S + 1/N + S/R with N >= 4r, S >= 4r C d0 and R >= 4r S (r >= 1, n, S > 0), then r d < n.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Proof of Theorem 1.1

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem count_from_ratio (r : ℕ) (hr : 1 ≤ r) (d n N S R C d₀ : ℝ) (hn : 0 < n)
    (hS : 0 < S) (hN : 4 * r ≤ N) (hSb : 4 * r * C * d₀ ≤ S)
    (hR : 4 * r * S ≤ R) (h : d / n ≤ C * d₀ / S + 1 / N + S / R) : r * d < n := by
  sorry

end ChalmersZiegler2026
