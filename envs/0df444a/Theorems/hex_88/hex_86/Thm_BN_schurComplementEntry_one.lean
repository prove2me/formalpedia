-- Prove2me | Theorems.hex_88.hex_86.Thm_BN_schurComplementEntry_one
-- name    : BN.schurComplementEntry_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:47:29.072294+00:00
-- url     : https://prove2.me/theorems/8886e547-e017-558a-ba21-54323e8fdd5b
-- title:
--   BN: schur Complement Entry one
-- statement:
--   Singleton Schur residual, before simplifying the `1 × 1` inverse.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L142-L148
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L142-L148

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
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.schurComplementEntry_one (A : Matrix ι ι ℝ) (q α j : ι) :
    schurComplementEntry A (fun _ : Fin 1 ↦ q) α j =
      A α j -
        A α q * ((A.submatrix (fun _ : Fin 1 ↦ q) (fun _ : Fin 1 ↦ q))⁻¹ 0 0) *
          A q j := by sorry
