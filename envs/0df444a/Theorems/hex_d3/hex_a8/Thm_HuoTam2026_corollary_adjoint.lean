-- Prove2me | Theorems.hex_d3.hex_a8.Thm_HuoTam2026_corollary_adjoint
-- name    : HuoTam2026.corollary_adjoint
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:45:24.234785+00:00
-- url     : https://prove2.me/theorems/d3a84197-e15e-5ae0-8076-79b7bcd14e10
-- title:
--   Corollary 2.2: the same bound with S replaced by sum w_i Z_i Z_i* (open)
-- statement:
--   det(I - sum w Z Z*)/|det(I-W)|^2 <= prod prod ((1+sigma)/(1-sigma))^{w}, equality iff common positive semidefinite inputs.
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Corollary 2.2

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

namespace HuoTam2026

open Matrix
open scoped ComplexOrder

theorem corollary_adjoint {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (det (1 - wSecondAdj w Z)).re / Complex.normSq (det (1 - wMean w Z)) ≤
        ∏ i, ∏ k, ((1 + singVal (Z i) k) / (1 - singVal (Z i) k)) ^ (w i) ∧
      ((det (1 - wSecondAdj w Z)).re / Complex.normSq (det (1 - wMean w Z)) =
          ∏ i, ∏ k, ((1 + singVal (Z i) k) / (1 - singVal (Z i) k)) ^ (w i) ↔
        ∃ A : Matrix n n ℂ, A.PosSemidef ∧ ∀ i, Z i = A) := by
  sorry

end HuoTam2026
