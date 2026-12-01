-- Prove2me | Theorems.hex_5f.hex_bf.Thm_KKPSpectral_BN_posPart_eq_of_nonneg
-- name    : KKPSpectral.BN.posPart_eq_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:44.685638+00:00
-- url     : https://prove2.me/theorems/5fbf1bf9-f1b3-5fe5-8210-8a947f14902d
-- title:
--   BN: pos Part eq of nonneg
-- statement:
--   The BN construction uses the pos Part eq of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L95-L97
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L95-L97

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

theorem KKPSpectral.BN.posPart_eq_of_nonneg (X : Matrix m n ℝ) {i : m} {j : n}
    (h : 0 ≤ X i j) : posPart X i j = X i j := by sorry

alias «BN».«posPart_eq_of_nonneg» := KKPSpectral.BN.posPart_eq_of_nonneg
