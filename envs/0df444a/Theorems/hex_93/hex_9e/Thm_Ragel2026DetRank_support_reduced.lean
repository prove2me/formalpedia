-- Prove2me | Theorems.hex_93.hex_9e.Thm_Ragel2026DetRank_support_reduced
-- name    : Ragel2026DetRank.support_reduced
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:10.101686+00:00
-- url     : https://prove2.me/theorems/939e6307-a5ff-5b36-a14f-18e7e360c087
-- title:
--   Eq. (4): the reduced alternating sum
-- statement:
--   For n >= 1 there is a nonempty index set I_0 on which the vectors w_r are pairwise distinct, with 2^n |A(T)| / |GL_n(F_2)| = sum over S ⊆ I_0 of (-1)^{|S| + d(S)} / D_{d(S)}.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Eq. (4)

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem support_reduced {n : ℕ} (hn : 1 ≤ n) (l : Fin n → Dual (ZMod 2) (Fin n → ZMod 2))
    (w : Fin n → Fin n → ZMod 2) (hw : ∀ r x, l r x = ∑ c, w r c * x c) :
    ∃ J : Finset (Fin n), J.Nonempty ∧ Set.InjOn w J ∧
      2 ^ n * ((glSupport (⨂ₜ[ZMod 2] r : Fin n, l r)).card : ℚ) /
          Fintype.card (GL (Fin n) (ZMod 2)) =
        ∑ S ∈ J.powerset, (-1) ^ (S.card + (rowsOn w S).rank) / D n (rowsOn w S).rank := by
  sorry

end Ragel2026DetRank
