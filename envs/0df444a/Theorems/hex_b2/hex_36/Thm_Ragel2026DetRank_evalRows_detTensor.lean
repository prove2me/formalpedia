-- Prove2me | Theorems.hex_b2.hex_36.Thm_Ragel2026DetRank_evalRows_detTensor
-- name    : Ragel2026DetRank.evalRows_detTensor
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:33.37436+00:00
-- url     : https://prove2.me/theorems/b236d7b4-9e4f-52b1-a8fe-9f1a56abffbe
-- title:
--   The determinant tensor evaluates to det(X)
-- statement:
--   Evaluating det_n at the rows of X gives the determinant of X, over any field.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Section 1

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem evalRows_detTensor {F : Type} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F) :
    evalRows (detTensor F n) X = X.det := by
  sorry

end Ragel2026DetRank
