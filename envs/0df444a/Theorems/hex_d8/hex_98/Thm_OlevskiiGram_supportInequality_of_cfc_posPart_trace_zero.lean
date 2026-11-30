-- Prove2me | Theorems.hex_d8.hex_98.Thm_OlevskiiGram_supportInequality_of_cfc_posPart_trace_zero
-- name    : OlevskiiGram.supportInequality_of_cfc_posPart_trace_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:06:58.253519+00:00
-- url     : https://prove2.me/theorems/d898bba6-75a1-5eac-93be-0dc0c18c637f
-- title:
--   Olevskii Gram: support Inequality of cfc pos Part trace zero
-- statement:
--   If the CFC positive part has zero trace, the support inequality is witnessed by
--   the zero cube vector.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1816-L1830
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1816-L1830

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

theorem OlevskiiGram.supportInequality_of_cfc_posPart_trace_zero
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hSym : RealSymmetric A)
    (htrace0 : (A⁺).trace = 0) :
    ∃ x : Fin N → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix (Fin N) (Fin N) ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by sorry
