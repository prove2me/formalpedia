-- Prove2me | Theorems.hex_66.hex_31.Thm_BN_schurComplementEntry_elimZ0_z_y
-- name    : BN.schurComplementEntry_elimZ0_z_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:23:31.563317+00:00
-- url     : https://prove2.me/theorems/663117b9-21fa-5ceb-bb8f-8156efee2035
-- title:
--   BN: schur Complement Entry elim Z0 z y
-- statement:
--   EL02: eliminating `idxZ0` does not change a `z`-`y` coupling. The
--   eliminated row on `{idxZ i}` is zero (`MX_z_z0`), even if `M idxZ0 (idxY j)`
--   is nonzero.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L195-L200
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L195-L200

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

theorem BN.schurComplementEntry_elimZ0_z_y (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (i : Fin k) (j : Fin p) :
    schurComplementEntry (M (Xconfig s t ρ x)) (fun _ : Fin 1 ↦ idxZ0)
      (idxZ i) (idxY j) =
      M (Xconfig s t ρ x) (idxZ i) (idxY j) := by sorry
