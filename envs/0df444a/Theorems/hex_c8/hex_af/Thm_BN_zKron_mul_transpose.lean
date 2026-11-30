-- Prove2me | Theorems.hex_c8.hex_af.Thm_BN_zKron_mul_transpose
-- name    : BN.zKron_mul_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:51:01.316169+00:00
-- url     : https://prove2.me/theorems/c8afab1b-7fb3-51b9-963e-0a22aa2315a6
-- title:
--   BN: z Kron mul transpose
-- statement:
--   The squared-Gram matrix of the `z`-vectors is `zKron * zKronᵀ`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L220-L244
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L220-L244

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

theorem BN.zKron_mul_transpose (s t : Fin k → ℝ) :
    (of fun i h : Fin k ↦ (zVec s t i ⬝ᵥ zVec s t h) ^ 2) =
      zKron s t * (zKron s t)ᵀ := by sorry
