-- Prove2me | Theorems.hex_94.hex_b1.Thm_BN_schurComplementEntry_elimZ0_y_z
-- name    : BN.schurComplementEntry_elimZ0_y_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:24:09.068124+00:00
-- url     : https://prove2.me/theorems/94b18d43-0d6b-5d4f-b41e-19a0513f87b6
-- title:
--   BN: schur Complement Entry elim Z0 y z
-- statement:
--   EL02: the opposite `y`-`z` coupling is likewise unchanged (`MX_z0_z`).
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L203-L208
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L203-L208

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

theorem BN.schurComplementEntry_elimZ0_y_z (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (j : Fin p) (i : Fin k) :
    schurComplementEntry (M (Xconfig s t ρ x)) (fun _ : Fin 1 ↦ idxZ0)
      (idxY j) (idxZ i) =
      M (Xconfig s t ρ x) (idxY j) (idxZ i) := by sorry
