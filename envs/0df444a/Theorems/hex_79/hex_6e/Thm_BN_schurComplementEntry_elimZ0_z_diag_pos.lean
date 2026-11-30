-- Prove2me | Theorems.hex_79.hex_6e.Thm_BN_schurComplementEntry_elimZ0_z_diag_pos
-- name    : BN.schurComplementEntry_elimZ0_z_diag_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:29:01.294129+00:00
-- url     : https://prove2.me/theorems/796e6a93-faa3-4f60-9cfd-e1b5fbee7470
-- title:
--   BN: schur Complement Entry elim Z0 z diag pos
-- statement:
--   EL03: after removing `idxZ0`, each remaining `z`-diagonal pivot is positive.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L310-L316
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L310-L316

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

theorem BN.schurComplementEntry_elimZ0_z_diag_pos (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) (i : Fin k) :
    0 < schurComplementEntry (M (Xconfig s t ρ x)) (fun _ : Fin 1 ↦ idxZ0)
      (idxZ i) (idxZ i) := by sorry
