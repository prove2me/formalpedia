-- Prove2me | Theorems.hex_a4.hex_90.Thm_OlevskiiGram_matrixToEuclidean_mem_convexHull_rankOneCube_of_loewner
-- name    : OlevskiiGram.matrixToEuclidean_mem_convexHull_rankOneCube_of_loewner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:26:36.953463+00:00
-- url     : https://prove2.me/theorems/a4905395-f521-55f4-9b0f-f246ab197c41
-- title:
--   Olevskii Gram: matrix To Euclidean mem convex Hull rank One Cube of loewner
-- statement:
--   For the compact rank-one cube image, the closed-convex-hull membership from
--   separation is ordinary convex-hull membership.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1744-L1752
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1744-L1752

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

theorem OlevskiiGram.matrixToEuclidean_mem_convexHull_rankOneCube_of_loewner
    {d : Type*} [Fintype d] [DecidableEq d]
    (T : Matrix d d ℝ) (hT : RealSymmetric T)
    (hTbetween : RealLoewnerBetweenZeroAndOne T) :
    matrixToEuclidean T ∈ convexHull ℝ (realRankOneCubeEuclideanSet d) := by sorry
