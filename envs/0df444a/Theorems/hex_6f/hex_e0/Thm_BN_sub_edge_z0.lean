-- Prove2me | Theorems.hex_6f.hex_e0.Thm_BN_sub_edge_z0
-- name    : BN.sub_edge_z0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:31:27.880931+00:00
-- url     : https://prove2.me/theorems/6fe0227f-3489-59be-96ca-87c2e249dc51
-- title:
--   BN: sub edge z0
-- statement:
--   The BN construction uses the sub edge z0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L315-L318
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L315-L318

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.sub_edge_z0 (i : Fin k) (α : ConfigIdx k p) :
    (e (idxZ0 : ConfigIdx k p) - e (idxZ (p := p) i)) α =
      if α = idxZ0 then (1 : ℝ) else if α = idxZ i then -1 else 0 := by sorry
