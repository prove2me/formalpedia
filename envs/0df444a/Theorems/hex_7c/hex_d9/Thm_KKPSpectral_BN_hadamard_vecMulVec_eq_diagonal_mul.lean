-- Prove2me | Theorems.hex_7c.hex_d9.Thm_KKPSpectral_BN_hadamard_vecMulVec_eq_diagonal_mul
-- name    : KKPSpectral.BN.hadamard_vecMulVec_eq_diagonal_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:27.844362+00:00
-- url     : https://prove2.me/theorems/7cd9a301-357c-5758-abd6-e3d8963c8f2e
-- title:
--   BN: hadamard vec Mul Vec eq diagonal mul
-- statement:
--   Hadamard product against a real rank-one matrix is a diagonal congruence.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L193-L198
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L193-L198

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

theorem KKPSpectral.BN.hadamard_vecMulVec_eq_diagonal_mul [Fintype n] [DecidableEq n]
    (v : n → ℝ) (Y : Matrix n n ℝ) :
    vecMulVec v v ⊙ Y = diagonal v * Y * diagonal v := by sorry

alias «BN».«hadamard_vecMulVec_eq_diagonal_mul» := KKPSpectral.BN.hadamard_vecMulVec_eq_diagonal_mul
