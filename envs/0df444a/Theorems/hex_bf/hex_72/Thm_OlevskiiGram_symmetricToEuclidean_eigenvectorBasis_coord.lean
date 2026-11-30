-- Prove2me | Theorems.hex_bf.hex_72.Thm_OlevskiiGram_symmetricToEuclidean_eigenvectorBasis_coord
-- name    : OlevskiiGram.symmetricToEuclidean_eigenvectorBasis_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:16.773124+00:00
-- url     : https://prove2.me/theorems/bf726d35-a196-5e85-8a87-508065d2d9b3
-- title:
--   Olevskii Gram: symmetric To Euclidean eigenvector Basis coord
-- statement:
--   Coordinate form of the sorted Euclidean eigenvector equation.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L984-L998
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L984-L998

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

theorem OlevskiiGram.symmetricToEuclidean_eigenvectorBasis_coord
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    ∀ r j,
      (∑ k, A j k * (hT.eigenvectorBasis hn r) k) =
        hT.eigenvalues hn r * (hT.eigenvectorBasis hn r) j := by sorry
