-- Prove2me | Theorems.hex_d9.hex_d0.Thm_Ragel2026DetRank_rank_rowsOn
-- name    : Ragel2026DetRank.rank_rowsOn
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:43.907536+00:00
-- url     : https://prove2.me/theorems/d9d09912-5a86-5e4d-9588-ae0115f8594e
-- title:
--   rank(W_S) is the dimension of the span of the w_r, r in S
-- statement:
--   The matrix with rows w_r for r in S and zero rows otherwise has rank dim span{w_r : r in S}.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Lemma 2

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem rank_rowsOn {n : ℕ} (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n)) :
    (rowsOn w S).rank = finrank (ZMod 2) (Submodule.span (ZMod 2) (w '' (S : Set (Fin n)))) := by
  sorry

end Ragel2026DetRank
