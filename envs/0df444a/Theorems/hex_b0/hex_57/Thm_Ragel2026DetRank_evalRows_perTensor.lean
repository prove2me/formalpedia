-- Prove2me | Theorems.hex_b0.hex_57.Thm_Ragel2026DetRank_evalRows_perTensor
-- name    : Ragel2026DetRank.evalRows_perTensor
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:45.866317+00:00
-- url     : https://prove2.me/theorems/b057aebc-c73a-5858-a506-c74cce6a1487
-- title:
--   The permanent tensor evaluates to per(X)
-- statement:
--   Evaluating per_n at the rows of X gives the permanent of X, over any field.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Section 1

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem evalRows_perTensor {F : Type} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F) :
    evalRows (perTensor F n) X = X.permanent := by
  sorry

end Ragel2026DetRank
