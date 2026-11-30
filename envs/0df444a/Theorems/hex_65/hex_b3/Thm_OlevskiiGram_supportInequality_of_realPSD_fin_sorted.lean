-- Prove2me | Theorems.hex_65.hex_b3.Thm_OlevskiiGram_supportInequality_of_realPSD_fin_sorted
-- name    : OlevskiiGram.supportInequality_of_realPSD_fin_sorted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:09:22.711279+00:00
-- url     : https://prove2.me/theorems/65b3dca7-32ae-557d-9191-2cbe75f5dbcf
-- title:
--   Olevskii Gram: support Inequality of real PSD fin sorted
-- statement:
--   For a positive semidefinite real symmetric test matrix, Ball--Prodromou gives a
--   single cube vector whose quadratic value dominates all trace pairings
--   `tr(AG)` with `0 ≤ G ≤ I`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1881-L1894
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1881-L1894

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

theorem OlevskiiGram.supportInequality_of_realPSD_fin_sorted
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A) :
    ∃ x : Fin (m + 1) → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by sorry
