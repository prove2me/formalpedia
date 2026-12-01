-- Prove2me | Theorems.hex_52.hex_33.Thm_KKPSpectral_BN_hadamard_sum
-- name    : KKPSpectral.BN.hadamard_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:23.860885+00:00
-- url     : https://prove2.me/theorems/5233797f-5c68-5da4-bd46-3ea4d0be19e0
-- title:
--   BN: hadamard sum
-- statement:
--   The BN construction uses the hadamard sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L200-L203
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L200-L203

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

theorem KKPSpectral.BN.hadamard_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℝ)
    (Y : Matrix m n ℝ) : (∑ i ∈ s, f i) ⊙ Y = ∑ i ∈ s, f i ⊙ Y := by sorry

alias «BN».«hadamard_sum» := KKPSpectral.BN.hadamard_sum
