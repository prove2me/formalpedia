-- Prove2me | Theorems.hex_c7.hex_b5.Thm_Ragel2026DetRank_final_bound
-- name    : Ragel2026DetRank.final_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:58.754401+00:00
-- url     : https://prove2.me/theorems/c7b50e07-7a04-5e39-951b-98c22be4295c
-- title:
--   The numerical estimate for n >= 3
-- statement:
--   For n >= 3, 1 + n/D_1 + C(n,2)/D_2 + (2^n - 1 - n - C(n,2))/D_3 < 2^n / (2^n - n - 1).
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Lemma 2, cases n = 3, n = 4, n >= 5

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem final_bound {n : ℕ} (hn : 3 ≤ n) :
    1 + n / D n 1 + (n.choose 2 : ℚ) / D n 2 + (2 ^ n - 1 - n - (n.choose 2 : ℚ)) / D n 3 <
      2 ^ n / (2 ^ n - n - 1) := by
  sorry

end Ragel2026DetRank
