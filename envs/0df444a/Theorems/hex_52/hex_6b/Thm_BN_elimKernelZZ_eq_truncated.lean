-- Prove2me | Theorems.hex_52.hex_6b.Thm_BN_elimKernelZZ_eq_truncated
-- name    : BN.elimKernelZZ_eq_truncated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:52:55.812197+00:00
-- url     : https://prove2.me/theorems/526b302f-9fcc-555a-be64-8d4101820bed
-- title:
--   BN: elim Kernel ZZ eq truncated
-- statement:
--   The BN construction uses the elim Kernel ZZ eq truncated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L810-L815
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L810-L815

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

theorem BN.elimKernelZZ_eq_truncated (t : Fin k → ℝ) (ht : ∀ i, 0 < t i)
    (a b : Fin k) :
    elimKernelZZ t a b =
      t a ^ 2 * truncatedSquare (fun i ↦ -1 / t i) t a b := by sorry
