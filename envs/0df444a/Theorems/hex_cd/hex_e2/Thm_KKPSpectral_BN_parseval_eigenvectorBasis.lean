-- Prove2me | Theorems.hex_cd.hex_e2.Thm_KKPSpectral_BN_parseval_eigenvectorBasis
-- name    : KKPSpectral.BN.parseval_eigenvectorBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:57:47.820859+00:00
-- url     : https://prove2.me/theorems/cde20847-3c7a-58f7-9d48-4a39f28fcfb8
-- title:
--   BN: parseval eigenvector Basis
-- statement:
--   The BN construction uses the parseval eigenvector Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L51-L63
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L51-L63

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

theorem KKPSpectral.BN.parseval_eigenvectorBasis (hB : B.IsHermitian) (x : n → ℝ) :
    ∑ k, ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := by sorry

alias «BN».«parseval_eigenvectorBasis» := KKPSpectral.BN.parseval_eigenvectorBasis
