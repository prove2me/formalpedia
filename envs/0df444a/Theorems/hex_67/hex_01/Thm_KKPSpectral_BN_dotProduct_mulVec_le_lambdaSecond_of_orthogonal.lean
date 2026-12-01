-- Prove2me | Theorems.hex_67.hex_01.Thm_KKPSpectral_BN_dotProduct_mulVec_le_lambdaSecond_of_orthogonal
-- name    : KKPSpectral.BN.dotProduct_mulVec_le_lambdaSecond_of_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:19.014707+00:00
-- url     : https://prove2.me/theorems/6701eabd-7930-5bde-8e86-8fccc77e904d
-- title:
--   BN: dot Product mul Vec le lambda Second of orthogonal
-- statement:
--   On the orthogonal complement of a top eigenvector, the Rayleigh form is at
--   most `lambdaSecond`.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L106-L158
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L106-L158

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

theorem KKPSpectral.BN.dotProduct_mulVec_le_lambdaSecond_of_orthogonal (hA : A.IsHermitian)
    [Nontrivial n] {x : n → ℝ} (hx : ∑ k, x k ^ 2 = 1)
    (horth :
      euclInner ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
          ⟨0, Fintype.card_pos⟩)
        (toLp 2 x) = 0) :
    x ⬝ᵥ A *ᵥ x ≤ lambdaSecond hA := by sorry

alias «BN».«dotProduct_mulVec_le_lambdaSecond_of_orthogonal» := KKPSpectral.BN.dotProduct_mulVec_le_lambdaSecond_of_orthogonal
