-- Prove2me | Theorems.hex_9e.hex_1a.Thm_KKPSpectral_BN_posSemidef_diagonal_mul_mul_diagonal
-- name    : KKPSpectral.BN.posSemidef_diagonal_mul_mul_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:27.688622+00:00
-- url     : https://prove2.me/theorems/9e1ac1e1-5630-5a72-a828-6682d4a00db4
-- title:
--   BN: pos Semidef diagonal mul mul diagonal
-- statement:
--   A real diagonal congruence preserves positive semidefiniteness.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L206-L210
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L206-L210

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

theorem KKPSpectral.BN.posSemidef_diagonal_mul_mul_diagonal [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosSemidef) (v : n → ℝ) :
    (diagonal v * Y * diagonal v).PosSemidef := by sorry

alias «BN».«posSemidef_diagonal_mul_mul_diagonal» := KKPSpectral.BN.posSemidef_diagonal_mul_mul_diagonal
