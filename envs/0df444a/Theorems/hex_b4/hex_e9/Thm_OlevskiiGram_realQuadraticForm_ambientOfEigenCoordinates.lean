-- Prove2me | Theorems.hex_b4.hex_e9.Thm_OlevskiiGram_realQuadraticForm_ambientOfEigenCoordinates
-- name    : OlevskiiGram.realQuadraticForm_ambientOfEigenCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:48.883947+00:00
-- url     : https://prove2.me/theorems/b4e9107c-223d-5639-9480-22269ffc271c
-- title:
--   Olevskii Gram: real Quadratic Form ambient Of Eigen Coordinates
-- statement:
--   If the rows are orthonormal eigenvectors of `A`, then the quadratic form of `A`
--   is diagonal on their span.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L806-L876
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L806-L876

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram

theorem OlevskiiGram.realQuadraticForm_ambientOfEigenCoordinates
    {d : Type*} [Fintype d] {m : ℕ}
    (A : Matrix d d ℝ) (v : Fin (m + 1) → d → ℝ) (s : ℕ → ℝ)
    (horth : ∀ i k, realDot (v i) (v k) = if i = k then 1 else 0)
    (heigen : ∀ r j, (∑ k, A j k * v r k) = s r * v r j)
    (w : Fin (m + 1) → ℝ) :
    realQuadraticForm A (ambientOfEigenCoordinates v w) =
      ∑ r : Fin (m + 1), s r * w r ^ 2 := by sorry
