-- Prove2me | Theorems.hex_72.hex_3c.Thm_P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52
-- name    : P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:46.877287+00:00
-- url     : https://prove2.me/theorems/723c916d-101a-42df-bbf6-c02b68342b27
-- title:
--   P2 M BN dot Product mul Vec eq sum eigenvalues  0d8bd7440a52: P2 M BN dot Product mul Vec eq sum eigenvalues  0d8bd7440a52
-- statement:
--   The Euclidean quadratic form expands in the ordered eigenbasis.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L76-L100
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L76-L100

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52 (hA : A.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x =
      ∑ i, hA.eigenvalues₀ i *
        euclInner ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
          finrank_euclideanSpace i) (toLp 2 x) ^ 2 := by sorry

alias «BN».«dotProduct_mulVec_eq_sum_eigenvalues₀» := P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52
