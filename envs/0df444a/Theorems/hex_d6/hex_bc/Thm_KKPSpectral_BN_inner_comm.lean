-- Prove2me | Theorems.hex_d6.hex_bc.Thm_KKPSpectral_BN_inner_comm
-- name    : KKPSpectral.BN.inner_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:39.597622+00:00
-- url     : https://prove2.me/theorems/d6bca638-12f7-532f-bfe0-2ff7fb91d9e3
-- title:
--   BN: inner comm
-- statement:
--   The Frobenius pairing is symmetric.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L42-L43
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L42-L43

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

theorem KKPSpectral.BN.inner_comm (B C : Matrix n n ℝ) : inner B C = inner C B := by sorry

alias «BN».«inner_comm» := KKPSpectral.BN.inner_comm
