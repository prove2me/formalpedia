-- Prove2me | Theorems.hex_8c.hex_7b.Thm_Ragel2026DetRank_card_rowSpace
-- name    : Ragel2026DetRank.card_rowSpace
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:39.232038+00:00
-- url     : https://prove2.me/theorems/8c7bacb9-b27c-5c66-a095-c43075c18855
-- title:
--   The row space of M_{k-1} has 2^{k-1} vectors
-- statement:
--   The number of v in F_2^n vanishing on coordinates k, ..., n-1 (0-indexed) is 2^k.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Lemma 1 (the paper's k is k + 1 here)

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem card_rowSpace {n : ℕ} (k : Fin n) :
    (univ.filter fun v : Fin n → ZMod 2 => ∀ j, k ≤ j → v j = 0).card = 2 ^ k.val := by
  sorry

end Ragel2026DetRank
