-- Prove2me | Theorems.hex_b4.hex_52.Thm_Ragel2026DetRank_lemma_2
-- name    : Ragel2026DetRank.lemma_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:08:08.899502+00:00
-- url     : https://prove2.me/theorems/b452fd1c-2f5b-56e8-aa74-5238263d6569
-- title:
--   Lemma 2: support size of a rank-1 tensor on GL_n(F_2)
-- statement:
--   For n >= 3 and a nonzero rank-1 tensor T over F_2, |A(T)| < |GL_n(F_2)| / (2^n - n - 1).
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Lemma 2, Eq. (3)

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem lemma_2 {n : ℕ} (hn : 3 ≤ n) (T : TensorSpace (ZMod 2) n) (hT : IsRankOne T) (h0 : T ≠ 0) :
    ((glSupport T).card : ℚ) < Fintype.card (GL (Fin n) (ZMod 2)) / (2 ^ n - n - 1) := by
  sorry

end Ragel2026DetRank
