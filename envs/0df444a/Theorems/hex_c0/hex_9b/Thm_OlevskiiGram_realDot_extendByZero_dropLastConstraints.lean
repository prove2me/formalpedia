-- Prove2me | Theorems.hex_c0.hex_9b.Thm_OlevskiiGram_realDot_extendByZero_dropLastConstraints
-- name    : OlevskiiGram.realDot_extendByZero_dropLastConstraints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:47:32.171225+00:00
-- url     : https://prove2.me/theorems/c09b8d40-259e-5bd3-809c-6ca3e209db80
-- title:
--   Olevskii Gram: real Dot extend By Zero drop Last Constraints
-- statement:
--   The dot product of a zero-extension with a full constraint vector is the dot
--   product against the truncated constraint vector.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L355-L362
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L355-L362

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

theorem OlevskiiGram.realDot_extendByZero_dropLastConstraints
    {ι : Type*} {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ) (x : Fin m → ℝ) (j : ι) :
    realDot (extendByZero x) (u j) =
      realDot x (dropLastConstraints u j) := by sorry
