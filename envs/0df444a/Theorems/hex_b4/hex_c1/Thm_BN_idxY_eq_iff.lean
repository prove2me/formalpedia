-- Prove2me | Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
-- name    : BN.idxY_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:55:53.739625+00:00
-- url     : https://prove2.me/theorems/b4c1997c-acd5-53e2-b7db-4844c3760301
-- title:
--   BN: idx Y eq iff
-- statement:
--   The BN construction uses the idx Y eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L297-L299
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L297-L299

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

theorem BN.idxY_eq_iff {j ℓ : Fin p} :
    (idxY (k := k) j : ConfigIdx k p) = idxY ℓ ↔ j = ℓ := by sorry
