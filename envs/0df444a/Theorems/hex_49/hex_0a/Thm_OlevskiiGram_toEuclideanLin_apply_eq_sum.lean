-- Prove2me | Theorems.hex_49.hex_0a.Thm_OlevskiiGram_toEuclideanLin_apply_eq_sum
-- name    : OlevskiiGram.toEuclideanLin_apply_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:37:59.22805+00:00
-- url     : https://prove2.me/theorems/490ae934-8ad0-5cb4-af28-d9928690120a
-- title:
--   Olevskii Gram: to Euclidean Lin apply eq sum
-- statement:
--   Coordinate form of the matrix action `A.toEuclideanLin`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L750-L755
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L750-L755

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

theorem OlevskiiGram.toEuclideanLin_apply_eq_sum
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) (i : d) :
    (A.toEuclideanLin x) i = ∑ j, A i j * x j := by sorry
