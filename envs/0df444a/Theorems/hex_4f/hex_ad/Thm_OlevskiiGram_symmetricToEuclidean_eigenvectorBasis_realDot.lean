-- Prove2me | Theorems.hex_4f.hex_ad.Thm_OlevskiiGram_symmetricToEuclidean_eigenvectorBasis_realDot
-- name    : OlevskiiGram.symmetricToEuclidean_eigenvectorBasis_realDot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:18:58.387125+00:00
-- url     : https://prove2.me/theorems/4fad80b1-2899-5e0d-b8d1-1c96afdf92d9
-- title:
--   Olevskii Gram: symmetric To Euclidean eigenvector Basis real Dot
-- statement:
--   Coordinate orthonormality of Mathlib's sorted Euclidean eigenbasis.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L967-L981
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L967-L981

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

theorem OlevskiiGram.symmetricToEuclidean_eigenvectorBasis_realDot
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    ∀ i k,
      realDot (fun j => (hT.eigenvectorBasis hn i) j)
        (fun j => (hT.eigenvectorBasis hn k) j) =
        if i = k then 1 else 0 := by sorry
