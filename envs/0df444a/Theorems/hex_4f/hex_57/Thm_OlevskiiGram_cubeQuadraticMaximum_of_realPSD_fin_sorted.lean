-- Prove2me | Theorems.hex_4f.hex_57.Thm_OlevskiiGram_cubeQuadraticMaximum_of_realPSD_fin_sorted
-- name    : OlevskiiGram.cubeQuadraticMaximum_of_realPSD_fin_sorted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:32:05.439064+00:00
-- url     : https://prove2.me/theorems/4f576e7f-d42f-458c-a563-910b9adce6e2
-- title:
--   Olevskii Gram: cube Quadratic Maximum of real PSD fin sorted
-- statement:
--   Ball--Prodromou in matrix form for a positive semidefinite real symmetric matrix,
--   using Mathlib's sorted Euclidean spectral data directly.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1868-L1874
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1868-L1874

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

theorem OlevskiiGram.cubeQuadraticMaximum_of_realPSD_fin_sorted
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A) :
    ∃ x : Fin (m + 1) → ℝ,
      InRealUnitCube x ∧ A.trace ≤ realQuadraticForm A x := by sorry
