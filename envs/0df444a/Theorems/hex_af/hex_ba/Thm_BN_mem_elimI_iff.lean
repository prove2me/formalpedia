-- Prove2me | Theorems.hex_af.hex_ba.Thm_BN_mem_elimI_iff
-- name    : BN.mem_elimI_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:46:41.980006+00:00
-- url     : https://prove2.me/theorems/afba7ba3-57ec-512f-bc2c-244f559fe850
-- title:
--   BN: mem elim I iff
-- statement:
--   The BN construction uses the mem elim I iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L439-L445
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L439-L445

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

theorem BN.mem_elimI_iff {m : ℕ} {a : Fin m.succ} : a ∈ elimI m ↔ a ≠ Fin.last m := by sorry
