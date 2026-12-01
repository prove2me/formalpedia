-- Prove2me | Theorems.hex_4e.hex_4a.Thm_KKPSpectral_BN_inner_vecMulVec_sub_single
-- name    : KKPSpectral.BN.inner_vecMulVec_sub_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:48.43896+00:00
-- url     : https://prove2.me/theorems/4e4a9d67-af8b-53a7-bc84-f1e4fdb55a23
-- title:
--   BN: inner vec Mul Vec sub single
-- statement:
--   The BN construction uses the inner vec Mul Vec sub single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L125-L158
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L125-L158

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

theorem KKPSpectral.BN.inner_vecMulVec_sub_single [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) {i j : n} (hij : i ≠ j) :
    inner C (vecMulVec (e i - e j) (e i - e j)) =
      C i i + C j j - 2 * C i j := by sorry

alias «BN».«inner_vecMulVec_sub_single» := KKPSpectral.BN.inner_vecMulVec_sub_single
