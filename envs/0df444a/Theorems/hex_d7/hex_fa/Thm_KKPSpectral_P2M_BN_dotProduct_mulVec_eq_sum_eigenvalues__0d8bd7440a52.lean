-- Prove2me | Theorems.hex_d7.hex_fa.Thm_KKPSpectral_P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52
-- name    : KKPSpectral.P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:19.064048+00:00
-- url     : https://prove2.me/theorems/d7fa1127-b76e-5952-9380-f41a6ed68828
-- title:
--   KKPSpectral: P2 M BN dot Product mul Vec eq sum eigenvalues  0d8bd7440a52
-- statement:
--   The Euclidean quadratic form expands in the ordered eigenbasis.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L78-L102
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L78-L102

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

theorem KKPSpectral.P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52 (hA : A.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x =
      ∑ i, hA.eigenvalues₀ i *
        euclInner ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
          finrank_euclideanSpace i) (toLp 2 x) ^ 2 := by sorry

alias «BN».«dotProduct_mulVec_eq_sum_eigenvalues₀» := KKPSpectral.P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52
