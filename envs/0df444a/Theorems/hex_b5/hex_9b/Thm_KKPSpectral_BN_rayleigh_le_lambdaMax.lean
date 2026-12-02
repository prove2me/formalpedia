-- Prove2me | Theorems.hex_b5.hex_9b.Thm_KKPSpectral_BN_rayleigh_le_lambdaMax
-- name    : KKPSpectral.BN.rayleigh_le_lambdaMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:08.519369+00:00
-- url     : https://prove2.me/theorems/b59b6dd2-ca52-5c97-8cb3-0d5e850d018c
-- title:
--   BN: rayleigh le lambda Max
-- statement:
--   The BN construction uses the rayleigh le lambda Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L93-L103
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L93-L103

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

theorem KKPSpectral.BN.rayleigh_le_lambdaMax [Nonempty n] (hB : B.IsHermitian) {u : n → ℝ}
    (hu : u ⬝ᵥ u = 1) :
    u ⬝ᵥ B *ᵥ u ≤ lambdaMax hB := by sorry

alias «BN».«rayleigh_le_lambdaMax» := KKPSpectral.BN.rayleigh_le_lambdaMax
