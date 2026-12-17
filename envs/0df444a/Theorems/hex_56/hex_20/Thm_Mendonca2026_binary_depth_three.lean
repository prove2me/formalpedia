-- Prove2me | Theorems.hex_56.hex_20.Thm_Mendonca2026_binary_depth_three
-- name    : Mendonca2026.binary_depth_three
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:42:48.098252+00:00
-- url     : https://prove2.me/theorems/5620b4d3-4188-5d75-88a1-e37de6ece32e
-- title:
--   Table 1, row N = 3: A_3^(2)(j) for j = 0..7 is 1, 1, 3, 4, 6, 6, 10, 11
-- statement:
--   For binary trees of depth 3 the counts at defects 0 to 7 are 1, 1, 3, 4, 6, 6, 10, 11.
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Table 1

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem binary_depth_three :
    A 2 3 0 = 1 ∧ A 2 3 1 = 1 ∧ A 2 3 2 = 3 ∧ A 2 3 3 = 4 ∧ A 2 3 4 = 6 ∧ A 2 3 5 = 6 ∧
      A 2 3 6 = 10 ∧ A 2 3 7 = 11 := by
  sorry

end Mendonca2026
