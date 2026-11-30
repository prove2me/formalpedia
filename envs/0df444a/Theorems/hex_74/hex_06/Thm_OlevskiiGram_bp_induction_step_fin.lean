-- Prove2me | Theorems.hex_74.hex_06.Thm_OlevskiiGram_bp_induction_step_fin
-- name    : OlevskiiGram.bp_induction_step_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:29.120789+00:00
-- url     : https://prove2.me/theorems/7406e9ae-cbc7-5537-96bc-eb0e5b4fb19a
-- title:
--   Olevskii Gram: bp induction step fin
-- statement:
--   One numerical Ball--Prodromou induction step in the `Fin`-indexed form used by
--   the coordinate theorem.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L555-L572
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L555-L572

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

theorem OlevskiiGram.bp_induction_step_fin
    (s : ℕ → ℝ) {m : ℕ}
    (xPrev : Fin m → ℝ) (xCur : Fin (m + 1) → ℝ)
    (hmax :
      (∑ i : Fin m, (s i - s m) * xPrev i ^ 2) ≤
        ∑ i : Fin m, (s i - s m) * xCur i.castSucc ^ 2)
    (hprev :
      (∑ i : Fin m, (s i - s m)) ≤
        ∑ i : Fin m, (s i - s m) * xPrev i ^ 2)
    (hnorm :
      (m + 1 : ℝ) ≤ ∑ i : Fin (m + 1), xCur i ^ 2)
    (hgap : 0 ≤ s m - s (m + 1)) :
    (∑ i : Fin (m + 1), (s i - s (m + 1)) * xCur i ^ 2) ≥
      ∑ i : Fin (m + 1), (s i - s (m + 1)) := by sorry
