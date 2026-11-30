-- Prove2me | Theorems.hex_63.hex_06.Thm_OlevskiiGram_supportInequality_from_diagonalBP
-- name    : OlevskiiGram.supportInequality_from_diagonalBP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:47:06.817607+00:00
-- url     : https://prove2.me/theorems/63068f45-eaa6-5fb2-8b35-2f2ed7703b75
-- title:
--   Olevskii Gram: support Inequality from diagonal BP
-- statement:
--   For a fixed symmetric test matrix, the positive-part support-function bound and
--   the Ball--Prodromou diagonal model give the support inequality needed for the
--   convex-hull separation argument.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L714-L728
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L714-L728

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

theorem OlevskiiGram.supportInequality_from_diagonalBP
    {d : Type*} [Fintype d] [DecidableEq d]
    (A Apos : Matrix d d ℝ)
    (hsupport : HasPositivePartSupportFunction A Apos)
    (hmodel : HasBallProdromouDiagonalModel A Apos.trace) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by sorry
