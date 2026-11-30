-- Prove2me | Theorems.hex_59.hex_a4.Thm_BN_elimSnoc_last
-- name    : BN.elimSnoc_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:21:55.913578+00:00
-- url     : https://prove2.me/theorems/59a423e8-3b03-5e38-bda7-d65b0370e86d
-- title:
--   BN: elim Snoc last
-- statement:
--   The BN construction uses the elim Snoc last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L334-L336
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L334-L336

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

theorem BN.elimSnoc_last {m : ℕ} (e : Fin m → Fin k) (z : Fin k) :
    elimSnoc e z (Fin.last m) = z := by sorry
