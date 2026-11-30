-- Prove2me | Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
-- name    : BN.idxY_ne_idxZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:56:56.527163+00:00
-- url     : https://prove2.me/theorems/cd10711e-564f-58a2-a6ef-0980c7537cd1
-- title:
--   BN: idx Y ne idx Z
-- statement:
--   The BN construction uses the idx Y ne idx Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L309-L311
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L309-L311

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

theorem BN.idxY_ne_idxZ (i : Fin k) (j : Fin p) :
    (idxY (k := k) j : ConfigIdx k p) ≠ idxZ i := by sorry
