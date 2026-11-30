-- Prove2me | Theorems.hex_82.hex_1e.Thm_BN_MX_z_z0
-- name    : BN.MX_z_z0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:20:38.797567+00:00
-- url     : https://prove2.me/theorems/821ecfa1-edb6-504b-8331-94ac1e4d35ab
-- title:
--   BN: MX z z0
-- statement:
--   The opposite `z`-`z₀` block entry vanishes by symmetry of `Xconfig`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L177-L181
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L177-L181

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

theorem BN.MX_z_z0 (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) :
    M (Xconfig s t ρ x) (idxZ i) idxZ0 = 0 := by sorry
