-- Prove2me | Theorems.hex_a3.hex_21.Thm_BN_elimRowY_last
-- name    : BN.elimRowY_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:03:01.011989+00:00
-- url     : https://prove2.me/theorems/a321da0c-1880-4467-ac4f-f15ca32fe11a
-- title:
--   BN: elim Row Y last
-- statement:
--   The BN construction uses the elim Row Y last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L588-L590
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L588-L590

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

theorem BN.elimRowY_last {m : ℕ} (e : Fin m → Fin k) (ℓ : Fin p) :
    elimRowY e ℓ (Fin.last m) = idxY ℓ := by sorry
