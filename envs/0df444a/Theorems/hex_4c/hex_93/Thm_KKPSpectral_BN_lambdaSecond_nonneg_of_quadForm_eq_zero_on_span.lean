-- Prove2me | Theorems.hex_4c.hex_93.Thm_KKPSpectral_BN_lambdaSecond_nonneg_of_quadForm_eq_zero_on_span
-- name    : KKPSpectral.BN.lambdaSecond_nonneg_of_quadForm_eq_zero_on_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:25.751889+00:00
-- url     : https://prove2.me/theorems/4c93c700-38e2-551c-96fb-18a0aeda2dd5
-- title:
--   BN: lambda Second nonneg of quad Form eq zero on span
-- statement:
--   If the quadratic form vanishes on `span {e i, e j}`, then `0 ≤ lambdaSecond`.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L281-L289
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L281-L289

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

theorem KKPSpectral.BN.lambdaSecond_nonneg_of_quadForm_eq_zero_on_span (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j)
    (h0 : ∀ x : n → ℝ,
      x ∈ Submodule.span ℝ ({Pi.single i (1 : ℝ), Pi.single j 1} : Set (n → ℝ)) →
        x ⬝ᵥ A *ᵥ x = 0) :
    0 ≤ lambdaSecond hA := by sorry

alias «BN».«lambdaSecond_nonneg_of_quadForm_eq_zero_on_span» := KKPSpectral.BN.lambdaSecond_nonneg_of_quadForm_eq_zero_on_span
