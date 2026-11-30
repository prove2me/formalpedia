-- Prove2me | Theorems.hex_c4.hex_92.Thm_BN_elimColArg_monotone
-- name    : BN.elimColArg_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:56:55.687059+00:00
-- url     : https://prove2.me/theorems/c492ed30-cc2b-52fc-8c2e-d527a0c33ffd
-- title:
--   BN: elim Col Arg monotone
-- statement:
--   The BN construction uses the elim Col Arg monotone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L955-L959
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L955-L959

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

theorem BN.elimColArg_monotone (t : Fin k → ℝ) (hmono : Monotone t)
    {m : ℕ} {e : Fin m → Fin k} (he : Monotone e)
    {jidx : Fin k} (hj : ∀ i, e i ≤ jidx) :
    Monotone (elimColArg t e jidx) := by sorry
