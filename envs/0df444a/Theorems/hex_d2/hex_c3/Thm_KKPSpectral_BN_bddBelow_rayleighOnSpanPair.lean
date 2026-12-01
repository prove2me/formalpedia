-- Prove2me | Theorems.hex_d2.hex_c3.Thm_KKPSpectral_BN_bddBelow_rayleighOnSpanPair
-- name    : KKPSpectral.BN.bddBelow_rayleighOnSpanPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:19.816829+00:00
-- url     : https://prove2.me/theorems/d2c3d6c0-3049-537e-838c-4ecebec848e2
-- title:
--   BN: bdd Below rayleigh On Span Pair
-- statement:
--   The BN construction uses the bdd Below rayleigh On Span Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L241-L259
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L241-L259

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

theorem KKPSpectral.BN.bddBelow_rayleighOnSpanPair {i j : n} :
    BddBelow (rayleighOnSpanPair A i j) := by sorry

alias «BN».«bddBelow_rayleighOnSpanPair» := KKPSpectral.BN.bddBelow_rayleighOnSpanPair
