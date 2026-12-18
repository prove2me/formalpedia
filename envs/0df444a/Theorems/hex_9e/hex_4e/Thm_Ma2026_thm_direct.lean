-- Prove2me | Theorems.hex_9e.hex_4e.Thm_Ma2026_thm_direct
-- name    : Ma2026.thm_direct
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:41:50.015758+00:00
-- url     : https://prove2.me/theorems/9e4e37ef-9c3c-5ba7-88cc-6b7715b29cdf
-- title:
--   Theorem 1 (conditions 1 to 3): a real majorant is minimal iff ran P and ran Q share no nonzero real vector iff Re ker P + Re ker Q spans R^n
-- statement:
--   Let A, B be Hermitian and X a real symmetric matrix with P = X - A and Q = X - B positive semidefinite. Then X is minimal among real symmetric common majorants of A and B if and only if no nonzero real vector lies in both ran P and ran Q, and this holds if and only if the real parts of the vectors in ker P and ker Q span R^n.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Theorem 1 (thm-direct), conditions 1, 2 and 3

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem thm_direct {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (X : Matrix n n ℝ) (hX : IsRealMajorant A B X) :
    (IsMinRealMajorant A B X ↔
      ∀ v : n → ℝ, realVec v ∈ LinearMap.range (toC X - A).mulVecLin →
        realVec v ∈ LinearMap.range (toC X - B).mulVecLin → v = 0) ∧
    ((∀ v : n → ℝ, realVec v ∈ LinearMap.range (toC X - A).mulVecLin →
        realVec v ∈ LinearMap.range (toC X - B).mulVecLin → v = 0) ↔
      Submodule.span ℝ ((fun z : n → ℂ => fun i => (z i).re) ''
        ((LinearMap.ker (toC X - A).mulVecLin : Set (n → ℂ)) ∪
          (LinearMap.ker (toC X - B).mulVecLin : Set (n → ℂ)))) = ⊤) := by
  sorry

end Ma2026
