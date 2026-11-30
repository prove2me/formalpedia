-- Prove2me | Theorems.hex_ac.hex_00.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_realPSD_fin
-- name    : OlevskiiGram.hasPositiveEigenCoordinateData_of_realPSD_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:55.007305+00:00
-- url     : https://prove2.me/theorems/ac00c670-544e-5294-baf7-ed2cd9b4ac3b
-- title:
--   Olevskii Gram: has Positive Eigen Coordinate Data of real PSD fin
-- statement:
--   For a positive semidefinite real symmetric matrix indexed by `Fin (m+1)`,
--   Mathlib's Hermitian spectral theorem supplies the explicit eigen-coordinate data
--   needed by the Ball--Prodromou diagonal model.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L896-L936
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L896-L936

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

theorem OlevskiiGram.hasPositiveEigenCoordinateData_of_realPSD_fin
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A)
    (hantiEig : Antitone (realSymmetric_isHermitian A hSym).eigenvalues) :
    HasPositiveEigenCoordinateData A A.trace := by sorry
