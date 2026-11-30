-- Prove2me | Theorems.hex_7d.hex_47.Thm_BN_edge_zy
-- name    : BN.edge_zy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:02:08.915131+00:00
-- url     : https://prove2.me/theorems/7d47273c-b4e9-5a86-ab57-bd66a4471342
-- title:
--   BN: edge zy
-- statement:
--   The BN construction uses the edge zy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L332-L337
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L332-L337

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

theorem BN.edge_zy (i : Fin k) (j : Fin p) (α β : ConfigIdx k p) :
    vecMulVec (e (idxZ (p := p) i) - e (idxY (k := k) j))
      (e (idxZ (p := p) i) - e (idxY (k := k) j)) α β =
      (if α = idxZ i then (1 : ℝ) else if α = idxY j then -1 else 0) *
      (if β = idxZ i then (1 : ℝ) else if β = idxY j then -1 else 0) := by sorry
