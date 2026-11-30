-- Prove2me | Theorems.hex_94.hex_fe.Thm_BN_zVec_dot_sq
-- name    : BN.zVec_dot_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:50:57.162677+00:00
-- url     : https://prove2.me/theorems/94fea45c-67c8-5003-ad35-533797994922
-- title:
--   BN: z Vec dot sq
-- statement:
--   Squared inner products of configuration `z`-vectors.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L211-L213
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L211-L213

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}

theorem BN.zVec_dot_sq (s t : Fin k → ℝ) (hs : ∀ i, 0 < s i) (i h : Fin k) :
    (zVec s t i ⬝ᵥ zVec s t h) ^ 2 = s i * s h * (1 + t i * t h) ^ 2 := by sorry
