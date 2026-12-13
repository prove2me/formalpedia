-- Prove2me | Theorems.hex_8e.hex_71.Thm_Ragel2026DetRank_supports_cover
-- name    : Ragel2026DetRank.supports_cover
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:09:00.92493+00:00
-- url     : https://prove2.me/theorems/8e710b54-2523-564f-a0a0-3424d18dea1f
-- title:
--   The supports of the summands cover GL_n(F_2)
-- statement:
--   If det_n is a sum of tensors T_1, ..., T_R over F_2, every X in GL_n(F_2) lies in the support of some T_i.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Proof of Theorem 3, covering step

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem supports_cover {n : ℕ} (R : ℕ) (t : Fin R → TensorSpace (ZMod 2) n)
    (h : detTensor (ZMod 2) n = ∑ i, t i) (X : GL (Fin n) (ZMod 2)) : ∃ i, X ∈ glSupport (t i) := by
  sorry

end Ragel2026DetRank
