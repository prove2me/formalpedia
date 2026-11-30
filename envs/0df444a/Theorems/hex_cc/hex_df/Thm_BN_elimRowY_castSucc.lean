-- Prove2me | Theorems.hex_cc.hex_df.Thm_BN_elimRowY_castSucc
-- name    : BN.elimRowY_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:36:31.050951+00:00
-- url     : https://prove2.me/theorems/ccdf1437-03fc-5e98-9396-f6d5e72ed61e
-- title:
--   BN: elim Row Y cast Succ
-- statement:
--   The BN construction uses the elim Row Y cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L592-L594
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L592-L594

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

theorem BN.elimRowY_castSucc {m : ℕ} (e : Fin m → Fin k) (ℓ : Fin p) (i : Fin m) :
    elimRowY e ℓ i.castSucc = idxZ (p := p) (e i) := by sorry
