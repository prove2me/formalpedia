-- Prove2me | Theorems.hex_50.hex_05.Thm_Ragel2026DetRank_tensorRank_per_le
-- name    : Ragel2026DetRank.tensorRank_per_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:30.910189+00:00
-- url     : https://prove2.me/theorems/5005a6c5-36c5-5432-98c2-c2fb75c15083
-- title:
--   Eq. (1): Trank(per_n) <= 2^n - n in characteristic 2
-- statement:
--   Over any field of characteristic 2, the tensor rank of per_n is at most 2^n - n.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Eq. (1)

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem tensorRank_per_le {F : Type} [Field F] {n : ℕ} [CharP F 2] : tensorRank (perTensor F n) ≤ 2 ^ n - n := by
  sorry

end Ragel2026DetRank
