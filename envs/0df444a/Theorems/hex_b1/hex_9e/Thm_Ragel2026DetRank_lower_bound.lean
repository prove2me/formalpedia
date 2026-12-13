-- Prove2me | Theorems.hex_b1.hex_9e.Thm_Ragel2026DetRank_lower_bound
-- name    : Ragel2026DetRank.lower_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:09:14.063737+00:00
-- url     : https://prove2.me/theorems/b19e4e8e-0fd6-5de4-90e4-ec0d8e3e75fc
-- title:
--   The lower bound R >= 2^n - n for n >= 3
-- statement:
--   For n >= 3, if det_n over F_2 is a sum of R rank-1 tensors then R >= 2^n - n.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Theorem 3, lower bound

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem lower_bound {n : ℕ} (hn : 3 ≤ n) (R : ℕ) (t : Fin R → TensorSpace (ZMod 2) n)
    (ht : ∀ i, IsRankOne (t i)) (h : detTensor (ZMod 2) n = ∑ i, t i) : 2 ^ n - n ≤ R := by
  sorry

end Ragel2026DetRank
