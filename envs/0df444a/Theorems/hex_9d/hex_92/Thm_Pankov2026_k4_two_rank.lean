-- Prove2me | Theorems.hex_9d.hex_92.Thm_Pankov2026_k4_two_rank
-- name    : Pankov2026.k4_two_rank
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:55:41.876483+00:00
-- url     : https://prove2.me/theorems/9d927730-a58c-523b-9214-88fbb1b1b97a
-- title:
--   Remark, k = 4: the 2-rank of D is 2k - 1 = 7
-- statement:
--   The span over F_2 of the block vectors of D has dimension 7.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Remark after Theorem 1

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem k4_two_rank (B : Finset (Finset (Fin 15))) (hB : IsPaperDesignK4 B) :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (indVec '' (B : Set (Finset (Fin 15))))) = 7 := by
  sorry

end Pankov2026
