-- Prove2me | Theorems.hex_50.hex_c4.Thm_BN_principal_cofactor_sign
-- name    : BN.principal_cofactor_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:36:32.665632+00:00
-- url     : https://prove2.me/theorems/50c46f1c-bb32-5f1d-801b-cdd942335a46
-- title:
--   BN: principal cofactor sign
-- statement:
--   EL05: a principal cofactor sign is `(-1)^{p+p} = 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L657-L658
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L657-L658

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
open Finset

theorem BN.principal_cofactor_sign (q : ℕ) : (-1 : ℝ) ^ (q + q) = 1 := by sorry
