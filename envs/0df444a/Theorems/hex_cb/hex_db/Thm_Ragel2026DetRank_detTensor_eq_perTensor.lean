-- Prove2me | Theorems.hex_cb.hex_db.Thm_Ragel2026DetRank_detTensor_eq_perTensor
-- name    : Ragel2026DetRank.detTensor_eq_perTensor
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:20.635179+00:00
-- url     : https://prove2.me/theorems/cbdb40f7-11ac-5093-b455-fb561d27920e
-- title:
--   In characteristic 2, det_n = per_n
-- statement:
--   Over a field of characteristic 2 the determinant and permanent tensors are equal.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Section 1, prior work; proof of Theorem 3

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem detTensor_eq_perTensor {F : Type} [Field F] {n : ℕ} [CharP F 2] : detTensor F n = perTensor F n := by
  sorry

end Ragel2026DetRank
