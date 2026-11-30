-- Prove2me | Theorems.hex_56.hex_b3.Thm_P2M_OlevskiiGram_trace_posPart_eq_sum_eigenvalues__7745c51eb1df
-- name    : P2M_OlevskiiGram_trace_posPart_eq_sum_eigenvalues__7745c51eb1df
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:46:29.464083+00:00
-- url     : https://prove2.me/theorems/56b35b5a-18fc-5c40-8027-65333afff006
-- title:
--   P2 M Olevskii Gram trace pos Part eq sum eigenvalues  7745c51eb1df: P2 M Olevskii Gram trace pos Part eq sum eigenvalues  7745c51eb1df
-- statement:
--   Trace of the CFC positive part, indexed by Mathlib's canonical sorted
--   eigenvalue list.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1343-L1357
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1343-L1357

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram

theorem P2M_OlevskiiGram_trace_posPart_eq_sum_eigenvalues__7745c51eb1df
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hSym : RealSymmetric A) :
    (A⁺).trace =
      ∑ i : Fin (Fintype.card n),
        ((realSymmetric_isHermitian A hSym).eigenvalues₀ i)⁺ := by sorry

alias «OlevskiiGram».«trace_posPart_eq_sum_eigenvalues₀» := P2M_OlevskiiGram_trace_posPart_eq_sum_eigenvalues__7745c51eb1df
