-- Prove2me | Theorems.hex_ce.hex_8d.Thm_Ragel2026DetRank_support_expansion
-- name    : Ragel2026DetRank.support_expansion
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:30.975796+00:00
-- url     : https://prove2.me/theorems/ce8d44bc-3281-57ba-b055-ac68c787d2e6
-- title:
--   Support size as an alternating sum of character sums
-- statement:
--   For T = l_1 ⊗ ... ⊗ l_n with l_r(x) = w_r · x, 2^n |A(T)| / |GL_n(F_2)| is the sum over S ⊆ [n] of (-1)^{|S|} times the character sum of the matrix W_S.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Lemma 2, evaluation of |A(T)|

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem support_expansion {n : ℕ} (l : Fin n → Dual (ZMod 2) (Fin n → ZMod 2))
    (w : Fin n → Fin n → ZMod 2) (hw : ∀ r x, l r x = ∑ c, w r c * x c) :
    2 ^ n * ((glSupport (⨂ₜ[ZMod 2] r : Fin n, l r)).card : ℚ) /
        Fintype.card (GL (Fin n) (ZMod 2)) =
      ∑ S : Finset (Fin n), (-1) ^ S.card * charSum (rowsOn w S) := by
  sorry

end Ragel2026DetRank
