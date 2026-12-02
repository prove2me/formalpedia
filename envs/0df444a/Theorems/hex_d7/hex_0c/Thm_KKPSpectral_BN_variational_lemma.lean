-- Prove2me | Theorems.hex_d7.hex_0c.Thm_KKPSpectral_BN_variational_lemma
-- name    : KKPSpectral.BN.variational_lemma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:45.767154+00:00
-- url     : https://prove2.me/theorems/d70cb338-6e19-51d0-855b-972b81b5d53d
-- title:
--   BN: variational lemma
-- statement:
--   The BN construction uses the variational lemma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L414-L477
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L414-L477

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

theorem KKPSpectral.BN.variational_lemma (hB : B.IsHermitian) {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    inner B X ≤ Real.sqrt (F hB) * Real.sqrt (inner X X) := by sorry

alias «BN».«variational_lemma» := KKPSpectral.BN.variational_lemma
