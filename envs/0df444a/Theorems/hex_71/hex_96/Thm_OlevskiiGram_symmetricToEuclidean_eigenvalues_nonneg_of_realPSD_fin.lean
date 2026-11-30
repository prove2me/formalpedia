-- Prove2me | Theorems.hex_71.hex_96.Thm_OlevskiiGram_symmetricToEuclidean_eigenvalues_nonneg_of_realPSD_fin
-- name    : OlevskiiGram.symmetricToEuclidean_eigenvalues_nonneg_of_realPSD_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:16.043311+00:00
-- url     : https://prove2.me/theorems/7196dbc1-830d-5d66-8dfe-a3579d1267fd
-- title:
--   Olevskii Gram: symmetric To Euclidean eigenvalues nonneg of real PSD fin
-- statement:
--   Sorted Euclidean eigenvalues are nonnegative under the project PSD predicate.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1001-L1028
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1001-L1028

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

theorem OlevskiiGram.symmetricToEuclidean_eigenvalues_nonneg_of_realPSD_fin
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    ∀ i, 0 ≤ hT.eigenvalues hn i := by sorry
