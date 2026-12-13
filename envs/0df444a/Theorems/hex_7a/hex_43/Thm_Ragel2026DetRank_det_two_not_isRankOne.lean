-- Prove2me | Theorems.hex_7a.hex_43.Thm_Ragel2026DetRank_det_two_not_isRankOne
-- name    : Ragel2026DetRank.det_two_not_isRankOne
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:08:21.955629+00:00
-- url     : https://prove2.me/theorems/7a437d82-361c-5371-9c1d-96a651cafa35
-- title:
--   det_2 is not rank-1 over F_2
-- statement:
--   The 2 x 2 determinant tensor over F_2 is not of the form l_1 ⊗ l_2.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Theorem 3, case n = 2

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem det_two_not_isRankOne : ¬ IsRankOne (detTensor (ZMod 2) 2) := by
  sorry

end Ragel2026DetRank
