-- Prove2me | Theorems.hex_a0.hex_fa.Thm_Ragel2026DetRank_sum_erase_duplicate
-- name    : Ragel2026DetRank.sum_erase_duplicate
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:56.736788+00:00
-- url     : https://prove2.me/theorems/a0faf0e6-38a4-52e5-a566-ab8fd02cc5e2
-- title:
--   Deleting a duplicate vector
-- statement:
--   If a ≠ b are in I and w_a = w_b, the alternating sum over subsets of I equals the alternating sum over subsets of I minus a.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Lemma 2, duplicates step

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem sum_erase_duplicate {n : ℕ} (w : Fin n → Fin n → ZMod 2) (I : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (h : w a = w b) :
    ∑ S ∈ I.powerset, (-1) ^ S.card * charSum (rowsOn w S) =
      ∑ S ∈ (I.erase a).powerset, (-1) ^ S.card * charSum (rowsOn w S) := by
  sorry

end Ragel2026DetRank
