-- Prove2me | Theorems.hex_72.hex_85.Thm_BN_castLE_proof_irrel
-- name    : BN.castLE_proof_irrel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:03:59.17779+00:00
-- url     : https://prove2.me/theorems/7285fd8a-b423-51a0-9afd-11d03b04da3c
-- title:
--   BN: cast LE proof irrel
-- statement:
--   The BN construction uses the cast LE proof irrel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1447-L1449
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1447-L1449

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

theorem BN.castLE_proof_irrel {n : ℕ} (h1 h2 : n ≤ k) :
    Fin.castLE h1 = Fin.castLE h2 := by sorry
