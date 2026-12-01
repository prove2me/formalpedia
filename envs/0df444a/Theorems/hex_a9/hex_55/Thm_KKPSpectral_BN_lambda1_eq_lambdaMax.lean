-- Prove2me | Theorems.hex_a9.hex_55.Thm_KKPSpectral_BN_lambda1_eq_lambdaMax
-- name    : KKPSpectral.BN.lambda1_eq_lambdaMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:35.313482+00:00
-- url     : https://prove2.me/theorems/a9551ada-3a01-53a7-876b-02855e39695d
-- title:
--   BN: lambda1 eq lambda Max
-- statement:
--   The BN construction uses the lambda1 eq lambda Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L303-L305
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L303-L305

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

theorem KKPSpectral.BN.lambda1_eq_lambdaMax [Nonempty V] :
    lambda1 G = lambdaMax (G.isHermitian_adjMatrix ℝ) := by sorry

alias «BN».«lambda1_eq_lambdaMax» := KKPSpectral.BN.lambda1_eq_lambdaMax
