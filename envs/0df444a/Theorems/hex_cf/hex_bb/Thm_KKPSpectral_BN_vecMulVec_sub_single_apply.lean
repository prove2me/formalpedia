-- Prove2me | Theorems.hex_cf.hex_bb.Thm_KKPSpectral_BN_vecMulVec_sub_single_apply
-- name    : KKPSpectral.BN.vecMulVec_sub_single_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:47.585423+00:00
-- url     : https://prove2.me/theorems/cfbbd696-60b0-50bf-a22e-a89236d6d8fc
-- title:
--   BN: vec Mul Vec sub single apply
-- statement:
--   Entries of the rank-one Laplacian `vecMulVec (e i - e j) (e i - e j)`.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L112-L121
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L112-L121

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

theorem KKPSpectral.BN.vecMulVec_sub_single_apply [DecidableEq n] {i j : n} (hij : i ≠ j)
    (a b : n) :
    vecMulVec (e i - e j) (e i - e j) a b =
      if a = i ∧ b = i then 1
      else if a = j ∧ b = j then 1
      else if a = i ∧ b = j then -1
      else if a = j ∧ b = i then -1
      else 0 := by sorry

alias «BN».«vecMulVec_sub_single_apply» := KKPSpectral.BN.vecMulVec_sub_single_apply
