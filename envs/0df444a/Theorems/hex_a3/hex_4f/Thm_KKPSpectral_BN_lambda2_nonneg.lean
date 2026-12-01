-- Prove2me | Theorems.hex_a3.hex_4f.Thm_KKPSpectral_BN_lambda2_nonneg
-- name    : KKPSpectral.BN.lambda2_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:35.718309+00:00
-- url     : https://prove2.me/theorems/a34fcc0c-320f-5e35-9ab5-ba8150a4a91e
-- title:
--   BN: lambda2 nonneg
-- statement:
--   **SP15.** A noncomplete graph on at least two vertices has `lambda2 ≥ 0`.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L308-L316
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L308-L316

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

theorem KKPSpectral.BN.lambda2_nonneg [Nontrivial V] (hG : G ≠ ⊤) : 0 ≤ lambda2 G := by sorry

alias «BN».«lambda2_nonneg» := KKPSpectral.BN.lambda2_nonneg
