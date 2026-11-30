-- Prove2me | Theorems.hex_cd.hex_3e.Thm_OlevskiiGram_supportInequality_from_upperBound_and_eigenCoordinateData
-- name    : OlevskiiGram.supportInequality_from_upperBound_and_eigenCoordinateData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:38:17.705127+00:00
-- url     : https://prove2.me/theorems/cd3eeef8-87e6-55fb-8754-cdcb76a7de35
-- title:
--   Olevskii Gram: support Inequality from upper Bound and eigen Coordinate Data
-- statement:
--   Any support-function upper bound `tr(AG) ≤ τ`, together with
--   Ball--Prodromou eigen-coordinate data proving `τ ≤ qᵀAq` for some cube vector,
--   gives the support inequality needed by the convex-hull argument.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1388-L1404
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1388-L1404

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

theorem OlevskiiGram.supportInequality_from_upperBound_and_eigenCoordinateData
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (τ : ℝ)
    (hupper : ∀ G : Matrix d d ℝ,
      RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
        (A * G).trace ≤ τ)
    (hdata : HasPositiveEigenCoordinateData A τ) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by sorry
