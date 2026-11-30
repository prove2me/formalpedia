-- Prove2me | Theorems.hex_6a.hex_ed.Thm_BN_elimSnoc_eq_finSnoc
-- name    : BN.elimSnoc_eq_finSnoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:23:29.804195+00:00
-- url     : https://prove2.me/theorems/6aedf1e8-1e89-5ebf-9e94-2110b6c40f83
-- title:
--   BN: elim Snoc eq fin Snoc
-- statement:
--   The BN construction uses the elim Snoc eq fin Snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L800-L808
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L800-L808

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

theorem BN.elimSnoc_eq_finSnoc {m : ℕ} (e : Fin m → Fin k) (z : Fin k) :
    elimSnoc e z = Fin.snoc e z := by sorry
