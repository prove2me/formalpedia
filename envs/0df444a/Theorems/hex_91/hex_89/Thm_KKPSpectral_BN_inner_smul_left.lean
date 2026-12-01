-- Prove2me | Theorems.hex_91.hex_89.Thm_KKPSpectral_BN_inner_smul_left
-- name    : KKPSpectral.BN.inner_smul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:41.868316+00:00
-- url     : https://prove2.me/theorems/9189c067-1a30-577c-bbc7-2450ecfca68c
-- title:
--   BN: inner smul left
-- statement:
--   The Frobenius pairing is homogeneous in the first argument.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L56-L58
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L56-L58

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
variable [Fintype n]

theorem KKPSpectral.BN.inner_smul_left (r : ℝ) (B C : Matrix n n ℝ) :
    inner (r • B) C = r * inner B C := by sorry

alias «BN».«inner_smul_left» := KKPSpectral.BN.inner_smul_left
