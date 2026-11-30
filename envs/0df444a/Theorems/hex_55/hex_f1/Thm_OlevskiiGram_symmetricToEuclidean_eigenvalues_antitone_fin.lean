-- Prove2me | Theorems.hex_55.hex_f1.Thm_OlevskiiGram_symmetricToEuclidean_eigenvalues_antitone_fin
-- name    : OlevskiiGram.symmetricToEuclidean_eigenvalues_antitone_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:15:56.537397+00:00
-- url     : https://prove2.me/theorems/55f11f79-48c1-5d3b-b98b-d4a2d6bc2ce0
-- title:
--   Olevskii Gram: symmetric To Euclidean eigenvalues antitone fin
-- statement:
--   The sorted self-adjoint eigenvalues supplied by Mathlib are antitone.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L939-L948
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L939-L948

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

theorem OlevskiiGram.symmetricToEuclidean_eigenvalues_antitone_fin
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) :
    Antitone
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)).eigenvalues
          (finrank_euclideanSpace_fin :
            Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1)) := by sorry
