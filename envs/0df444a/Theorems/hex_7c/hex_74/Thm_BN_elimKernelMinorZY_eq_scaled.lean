-- Prove2me | Theorems.hex_7c.hex_74.Thm_BN_elimKernelMinorZY_eq_scaled
-- name    : BN.elimKernelMinorZY_eq_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:56:59.951246+00:00
-- url     : https://prove2.me/theorems/7c74426a-4660-5a36-a418-fa10c6fe400d
-- title:
--   BN: elim Kernel Minor ZY eq scaled
-- statement:
--   The BN construction uses the elim Kernel Minor ZY eq scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L961-L971
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L961-L971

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

theorem BN.elimKernelMinorZY_eq_scaled (t : Fin k → ℝ) (ht : ∀ i, 0 < t i)
    (xval : ℝ) {m : ℕ} (e : Fin m → Fin k) (jidx : Fin k) (a b : Fin m.succ) :
    elimKernelMinorZY t xval e jidx a b =
      (if a = Fin.last m then (1 : ℝ) else t (elimSnoc e jidx a) ^ 2) *
        truncatedSquare (elimRowArg t xval e jidx) (elimColArg t e jidx) a b := by sorry
