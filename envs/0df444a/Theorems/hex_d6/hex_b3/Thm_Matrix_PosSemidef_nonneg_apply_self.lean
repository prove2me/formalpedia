-- Prove2me | Theorems.hex_d6.hex_b3.Thm_Matrix_PosSemidef_nonneg_apply_self
-- name    : Matrix.PosSemidef.nonneg_apply_self
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:28:30.020922+00:00
-- url     : https://prove2.me/theorems/d6b3256b-fd48-5be5-bd04-cbc8017e80b2
-- title:
--   Matrix Pos Semidef: nonneg apply self
-- statement:
--   The source theorem `Matrix.PosSemidef.nonneg_apply_self` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LinearAlgebra.lean#L8-L12

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef

theorem Matrix.PosSemidef.nonneg_apply_self {n R : Type*} [CommRing R] [PartialOrder R]
    [StarRing R] {M : Matrix n n R} (hM : M.PosSemidef) (i : n) : 0 ≤ M i i := by sorry
