-- Prove2me | Theorems.hex_66.hex_e4.Thm_Mendonca2026_depth_two_seeds
-- name    : Mendonca2026.depth_two_seeds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:41:57.711933+00:00
-- url     : https://prove2.me/theorems/66e4a93b-cdef-5942-9032-2b098f5e1143
-- title:
--   Equation (depth-two-seeds): the counts at depth 2
-- statement:
--   For q >= 2, A q 2 j equals 1 for j < q, 2 for j = q, q for j = q + 1, and 0 for larger j.
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Equation (depth-two-seeds)

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem depth_two_seeds (q j : ℕ) (hq : 2 ≤ q) :
    A q 2 j = if j < q then 1 else if j = q then 2 else if j = q + 1 then q else 0 := by
  sorry

end Mendonca2026
