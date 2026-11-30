-- Prove2me | Theorems.hex_ab.hex_02.Thm_BN_extendByZeroT_z_right
-- name    : BN.extendByZeroT_z_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:53:10.399406+00:00
-- url     : https://prove2.me/theorems/ab029c15-0bf2-51c7-9fc5-95bbf57fa6e1
-- title:
--   BN: extend By Zero T z right
-- statement:
--   The BN construction uses the extend By Zero T z right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1389-L1392
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1389-L1392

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

theorem BN.extendByZeroT_z_right (R : Matrix (Fin p) (Fin p) ℝ) (α : ConfigIdx k p)
    (i : Fin k) :
    extendByZeroT (k := k) R α (idxZ i) = 0 := by sorry
