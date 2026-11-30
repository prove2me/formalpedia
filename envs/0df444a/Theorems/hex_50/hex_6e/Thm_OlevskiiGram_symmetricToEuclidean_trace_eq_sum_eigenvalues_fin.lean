-- Prove2me | Theorems.hex_50.hex_6e.Thm_OlevskiiGram_symmetricToEuclidean_trace_eq_sum_eigenvalues_fin
-- name    : OlevskiiGram.symmetricToEuclidean_trace_eq_sum_eigenvalues_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:16.667393+00:00
-- url     : https://prove2.me/theorems/506e38d2-4a6b-53b6-8f2d-cd11dd07b0c0
-- title:
--   Olevskii Gram: symmetric To Euclidean trace eq sum eigenvalues fin
-- statement:
--   The trace of a real matrix agrees with the sum of Mathlib's sorted eigenvalues.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1031-L1050
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1031-L1050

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

theorem OlevskiiGram.symmetricToEuclidean_trace_eq_sum_eigenvalues_fin
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    A.trace = ∑ i, hT.eigenvalues hn i := by sorry
