-- Prove2me | Theorems.hex_8e.hex_ad.Thm_BN_idxZ_comp_snoc
-- name    : BN.idxZ_comp_snoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:52:06.451685+00:00
-- url     : https://prove2.me/theorems/8ead3710-7902-55a1-88d4-0a309f5903d2
-- title:
--   BN: idx Z comp snoc
-- statement:
--   The BN construction uses the idx Z comp snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1075-L1077
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1075-L1077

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

theorem BN.idxZ_comp_snoc {m : ℕ} (e : Fin m → Fin k) (z : Fin k) :
    idxZ (p := p) ∘ Fin.snoc e z = idxZ (p := p) ∘ elimSnoc e z := by sorry
