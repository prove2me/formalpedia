-- Prove2me | Theorems.hex_75.hex_70.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_realPSD_fin_sorted_of_trace
-- name    : OlevskiiGram.hasPositiveEigenCoordinateData_of_realPSD_fin_sorted_of_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:54:04.544441+00:00
-- url     : https://prove2.me/theorems/75708c74-dd38-51ab-b312-7315843f649d
-- title:
--   Olevskii Gram: has Positive Eigen Coordinate Data of real PSD fin sorted of trace
-- statement:
--   Mathlib's sorted Euclidean spectral data gives the project's positive
--   eigen-coordinate data once the trace has been identified with the sorted
--   eigenvalue sum.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1057-L1102
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1057-L1102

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

theorem OlevskiiGram.hasPositiveEigenCoordinateData_of_realPSD_fin_sorted_of_trace
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A)
    (htraceSorted :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
        finrank_euclideanSpace_fin
      A.trace = ∑ i, hT.eigenvalues hn i) :
    HasPositiveEigenCoordinateData A A.trace := by sorry
