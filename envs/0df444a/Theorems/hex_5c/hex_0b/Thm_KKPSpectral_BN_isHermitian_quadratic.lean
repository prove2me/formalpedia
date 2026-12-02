-- Prove2me | Theorems.hex_5c.hex_0b.Thm_KKPSpectral_BN_isHermitian_quadratic
-- name    : KKPSpectral.BN.isHermitian_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:57:47.89035+00:00
-- url     : https://prove2.me/theorems/5c0b14f8-e2cd-5c02-a0b9-f26c0ee33115
-- title:
--   BN: is Hermitian quadratic
-- statement:
--   The BN construction uses the is Hermitian quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L69-L84
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L69-L84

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

theorem KKPSpectral.BN.isHermitian_quadratic (hB : B.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ B *ᵥ x =
      ∑ k, hB.eigenvalues k *
        ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ x) ^ 2 := by sorry

alias «BN».«isHermitian_quadratic» := KKPSpectral.BN.isHermitian_quadratic
