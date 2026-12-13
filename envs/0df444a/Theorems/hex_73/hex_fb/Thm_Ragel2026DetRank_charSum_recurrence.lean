-- Prove2me | Theorems.hex_73.hex_fb.Thm_Ragel2026DetRank_charSum_recurrence
-- name    : Ragel2026DetRank.charSum_recurrence
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:05.24766+00:00
-- url     : https://prove2.me/theorems/73fb75ad-8178-53a2-8c68-ac198c9a5e3c
-- title:
--   The recurrence for the character sums
-- statement:
--   2^k χ(k) + (2^n - 2^k) χ(k + 1) = 0, where χ(d) is the normalized character sum at the diagonal matrix with d leading ones, for 0 <= k < n.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Lemma 1, recurrence (the paper's k is k + 1 here)

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem charSum_recurrence {n : ℕ} (k : Fin n) :
    2 ^ k.val * charSum (partialId n k) + (2 ^ n - 2 ^ k.val) * charSum (partialId n (k.val + 1)) =
      0 := by
  sorry

end Ragel2026DetRank
