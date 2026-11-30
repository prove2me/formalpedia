-- Prove2me | Theorems.hex_59.hex_7f.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment_card
-- name    : OlevskiiGram.hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:59.257139+00:00
-- url     : https://prove2.me/theorems/597f1625-ad3c-4984-ba5e-764676622d40
-- title:
--   Olevskii Gram: has Positive Eigen Coordinate Data of sorted positive Initial Segment card
-- statement:
--   The same positive initial segment construction for an arbitrary finite
--   coordinate type, indexed through Mathlib's canonical sorted eigenvalue list.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1283-L1352
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1283-L1352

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

theorem OlevskiiGram.hasPositiveEigenCoordinateData_of_sorted_positiveInitialSegment_card
    {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ}
    (hN : m + 1 ≤ Fintype.card d)
    (A : Matrix d d ℝ) (hSym : RealSymmetric A)
    (τ : ℝ)
    (hpos :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
        finrank_euclideanSpace
      ∀ r : Fin (m + 1), 0 ≤ hT.eigenvalues hn (Fin.castLE hN r))
    (htrace :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ d) = Fintype.card d :=
        finrank_euclideanSpace
      τ = ∑ r : Fin (m + 1), hT.eigenvalues hn (Fin.castLE hN r)) :
    HasPositiveEigenCoordinateData A τ := by sorry
