-- Prove2me | Theorems.hex_9f.hex_29.Thm_KKPSpectral_BN_euclInner_smul_right
-- name    : KKPSpectral.BN.euclInner_smul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:06.64475+00:00
-- url     : https://prove2.me/theorems/9f290a16-211a-5bb2-a5da-a16fb5640d52
-- title:
--   BN: eucl Inner smul right
-- statement:
--   The BN construction uses the eucl Inner smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L73-L75
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L73-L75

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem KKPSpectral.BN.euclInner_smul_right (x y : EuclideanSpace ℝ n) (c : ℝ) :
    euclInner x (c • y) = c * euclInner x y := by sorry

alias «BN».«euclInner_smul_right» := KKPSpectral.BN.euclInner_smul_right
