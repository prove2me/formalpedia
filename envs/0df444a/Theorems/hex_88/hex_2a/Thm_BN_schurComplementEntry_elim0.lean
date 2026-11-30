-- Prove2me | Theorems.hex_88.hex_2a.Thm_BN_schurComplementEntry_elim0
-- name    : BN.schurComplementEntry_elim0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:08:55.731996+00:00
-- url     : https://prove2.me/theorems/882a3798-f690-4667-a7c3-8938cd5b407f
-- title:
--   BN: schur Complement Entry elim0
-- statement:
--   Empty elimination: the residual is the original entry and the denominator is `1`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L121-L124
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L121-L124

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

theorem BN.schurComplementEntry_elim0 (A : Matrix ι ι ℝ) (e : Fin 0 → ι) (α j : ι) :
    schurComplementEntry A e α j = A α j ∧ (A.submatrix e e).det = 1 := by sorry
