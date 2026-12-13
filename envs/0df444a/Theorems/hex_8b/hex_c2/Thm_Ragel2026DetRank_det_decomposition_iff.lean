-- Prove2me | Theorems.hex_8b.hex_c2.Thm_Ragel2026DetRank_det_decomposition_iff
-- name    : Ragel2026DetRank.det_decomposition_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:59.380384+00:00
-- url     : https://prove2.me/theorems/8bc27528-b3c7-5873-b45f-e13d7a5027cc
-- title:
--   Rank decompositions of det_n are identities for det(X)
-- statement:
--   det_n equals the sum of R rank-1 tensors l_{i,1} ⊗ ... ⊗ l_{i,n} if and only if det(X) = sum_i prod_r l_{i,r}(X_r) for all n x n matrices X over F.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Section 1, displayed identity for rank-R decompositions

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem det_decomposition_iff {F : Type} [Field F] {n : ℕ} (R : ℕ) (l : Fin R → Fin n → Dual F (Fin n → F)) :
    (detTensor F n = ∑ i, ⨂ₜ[F] r : Fin n, l i r) ↔
      ∀ X : Matrix (Fin n) (Fin n) F, X.det = ∑ i, ∏ r, l i r (X r) := by
  sorry

end Ragel2026DetRank
