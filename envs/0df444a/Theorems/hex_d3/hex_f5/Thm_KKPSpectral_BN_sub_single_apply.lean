-- Prove2me | Theorems.hex_d3.hex_f5.Thm_KKPSpectral_BN_sub_single_apply
-- name    : KKPSpectral.BN.sub_single_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:24.47313+00:00
-- url     : https://prove2.me/theorems/d3f5b25d-775c-5b96-a601-da649df92842
-- title:
--   BN: sub single apply
-- statement:
--   The vector `e i - e j` in coordinates.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L106-L109
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L106-L109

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

theorem KKPSpectral.BN.sub_single_apply [DecidableEq n] {i j : n} (hij : i ≠ j) (a : n) :
    (e i - e j) a = if a = i then (1 : ℝ) else if a = j then -1 else 0 := by sorry

alias «BN».«sub_single_apply» := KKPSpectral.BN.sub_single_apply
