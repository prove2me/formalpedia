-- Prove2me | Theorems.hex_90.hex_39.Thm_KKPSpectral_BN_vecMulVec_mulVec_real
-- name    : KKPSpectral.BN.vecMulVec_mulVec_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:57:50.37586+00:00
-- url     : https://prove2.me/theorems/9039294b-a6f9-55ac-a535-c29a6ce3de3c
-- title:
--   BN: vec Mul Vec mul Vec real
-- statement:
--   The BN construction uses the vec Mul Vec mul Vec real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L65-L67
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L65-L67

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem KKPSpectral.BN.vecMulVec_mulVec_real (u v x : n → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by sorry

alias «BN».«vecMulVec_mulVec_real» := KKPSpectral.BN.vecMulVec_mulVec_real
