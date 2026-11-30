-- Prove2me | Theorems.hex_50.hex_cb.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment
-- name    : OlevskiiGram.hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:30.952527+00:00
-- url     : https://prove2.me/theorems/50cb32d6-859f-5892-8737-b47069411f7d
-- title:
--   Olevskii Gram: has Positive Eigen Coordinate Data of sorted positive Initial Segment
-- statement:
--   An initial segment of Mathlib's sorted Euclidean eigenbasis gives the positive
--   eigen-coordinate data consumed by Ball--Prodromou.  The hypotheses say that the
--   selected `m+1` sorted eigenvalues are nonnegative and have total `τ`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1210-L1277
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1210-L1277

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

theorem OlevskiiGram.hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment
    {N m : ℕ} (hN : m + 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hSym : RealSymmetric A)
    (τ : ℝ)
    (hpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      ∀ r : Fin (m + 1), 0 ≤ hT.eigenvalues hn (Fin.castLE hN r))
    (htrace :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
        finrank_euclideanSpace_fin
      τ = ∑ r : Fin (m + 1), hT.eigenvalues hn (Fin.castLE hN r)) :
    HasPositiveEigenCoordinateData A τ := by sorry
