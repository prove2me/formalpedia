-- Prove2me | Theorems.hex_54.hex_a5.Thm_BN_elimC0_eq_sum_scaled
-- name    : BN.elimC0_eq_sum_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:15:55.095481+00:00
-- url     : https://prove2.me/theorems/54a5c94d-c96e-5be8-bac1-50c8a4a35503
-- title:
--   BN: elim C0 eq sum scaled
-- statement:
--   The BN construction uses the elim C0 eq sum scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1983-L2001
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1983-L2001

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

theorem BN.elimC0_eq_sum_scaled (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) :
    elimC0 s t ρ x =
      (M (Xconfig s t ρ x) idxZ0 idxZ0)⁻¹ •
          vecMulVec (fun α => M (Xconfig s t ρ x) α idxZ0)
            (fun α => M (Xconfig s t ρ x) α idxZ0) +
        ∑ j : Fin k,
          (elimPivot s t ρ x j)⁻¹ •
            vecMulVec (elimRes s t ρ x j) (elimRes s t ρ x j) := by sorry
