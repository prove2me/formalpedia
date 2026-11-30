-- Prove2me | Theorems.hex_4a.hex_a4.Thm_BN_schurComplementEntry_elimZ0_z_z
-- name    : BN.schurComplementEntry_elimZ0_z_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:48:33.37415+00:00
-- url     : https://prove2.me/theorems/4aa4d7c4-44a4-566d-8ae6-60a8a77f2e55
-- title:
--   BN: schur Complement Entry elim Z0 z z
-- statement:
--   EL02: eliminating `idxZ0` does not change a `z`-`z` entry. The eliminated
--   column on `{idxZ i}` is zero (`MX_z0_z`).
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L185-L190
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L185-L190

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

theorem BN.schurComplementEntry_elimZ0_z_z (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (i h : Fin k) :
    schurComplementEntry (M (Xconfig s t ρ x)) (fun _ : Fin 1 ↦ idxZ0)
      (idxZ i) (idxZ h) =
      M (Xconfig s t ρ x) (idxZ i) (idxZ h) := by sorry
