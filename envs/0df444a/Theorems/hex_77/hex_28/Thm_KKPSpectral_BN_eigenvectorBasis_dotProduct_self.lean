-- Prove2me | Theorems.hex_77.hex_28.Thm_KKPSpectral_BN_eigenvectorBasis_dotProduct_self
-- name    : KKPSpectral.BN.eigenvectorBasis_dotProduct_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:57:47.812456+00:00
-- url     : https://prove2.me/theorems/7728f3c1-98b7-5bb0-893c-08c325a47cd2
-- title:
--   BN: eigenvector Basis dot Product self
-- statement:
--   The BN construction uses the eigenvector Basis dot Product self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L37-L42
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L37-L42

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

theorem KKPSpectral.BN.eigenvectorBasis_dotProduct_self (hB : B.IsHermitian) (i : n) :
    (hB.eigenvectorBasis i : n → ℝ) ⬝ᵥ (hB.eigenvectorBasis i : n → ℝ) = 1 := by sorry

alias «BN».«eigenvectorBasis_dotProduct_self» := KKPSpectral.BN.eigenvectorBasis_dotProduct_self
