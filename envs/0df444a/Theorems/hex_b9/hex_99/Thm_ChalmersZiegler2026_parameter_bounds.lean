-- Prove2me | Theorems.hex_b9.hex_99.Thm_ChalmersZiegler2026_parameter_bounds
-- name    : ChalmersZiegler2026.parameter_bounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:30:02.049107+00:00
-- url     : https://prove2.me/theorems/b99970eb-94b5-5700-81ee-b467f8a0fa2f
-- title:
--   The parameter inequalities of Section 3
-- statement:
--   With j = 2k + 2, Lambda = j(k + 1), t_i = 16 Lambda + 2 j i, s_i = 2^(2 t_i), m = 80 Lambda: k s_i^2 <= 2^(j + 72 Lambda) < 2^m for i < k, 2^j = 4 (2^k)^2 >= 2k^2 + k, and t_i <= 18 Lambda, 2 t_i <= 2m, 2m + j <= 13 t_i for i < k.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Section 3, parameter display

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem parameter_bounds (k : ℕ) :
    (∀ i < k, k * (2 ^ (2 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i))) ^ 2
        ≤ 2 ^ ((2 * k + 2) + 72 * ((2 * k + 2) * (k + 1)))) ∧
    2 ^ ((2 * k + 2) + 72 * ((2 * k + 2) * (k + 1))) < 2 ^ (80 * ((2 * k + 2) * (k + 1))) ∧
    2 ^ (2 * k + 2) = 4 * (2 ^ k) ^ 2 ∧ 2 * k ^ 2 + k ≤ 2 ^ (2 * k + 2) ∧
    (∀ i < k,
      16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i ≤ 18 * ((2 * k + 2) * (k + 1)) ∧
      2 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i)
        ≤ 2 * (80 * ((2 * k + 2) * (k + 1))) ∧
      2 * (80 * ((2 * k + 2) * (k + 1))) + (2 * k + 2)
        ≤ 13 * (16 * ((2 * k + 2) * (k + 1)) + 2 * (2 * k + 2) * i)) := by
  sorry

end ChalmersZiegler2026
