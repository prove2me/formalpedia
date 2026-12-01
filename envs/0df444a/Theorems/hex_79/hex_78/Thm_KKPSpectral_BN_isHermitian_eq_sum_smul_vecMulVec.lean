-- Prove2me | Theorems.hex_79.hex_78.Thm_KKPSpectral_BN_isHermitian_eq_sum_smul_vecMulVec
-- name    : KKPSpectral.BN.isHermitian_eq_sum_smul_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:24.575164+00:00
-- url     : https://prove2.me/theorems/797800cf-15bb-521b-ad92-2252b1b901ee
-- title:
--   BN: is Hermitian eq sum smul vec Mul Vec
-- statement:
--   The unitary diagonalization of a real Hermitian matrix expands as a sum of
--   real rank-one terms.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L182-L190
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L182-L190

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}

theorem KKPSpectral.BN.isHermitian_eq_sum_smul_vecMulVec [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = ∑ k, hA.eigenvalues k •
      vecMulVec ((hA.eigenvectorUnitary : Matrix n n ℝ).col k)
        ((hA.eigenvectorUnitary : Matrix n n ℝ).col k) := by sorry

alias «BN».«isHermitian_eq_sum_smul_vecMulVec» := KKPSpectral.BN.isHermitian_eq_sum_smul_vecMulVec
