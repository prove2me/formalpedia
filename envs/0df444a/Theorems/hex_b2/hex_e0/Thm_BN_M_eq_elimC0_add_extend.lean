-- Prove2me | Theorems.hex_b2.hex_e0.Thm_BN_M_eq_elimC0_add_extend
-- name    : BN.M_eq_elimC0_add_extend
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:08:11.635303+00:00
-- url     : https://prove2.me/theorems/b2e0e42e-0a73-5b9c-a887-1f12191fc3d7
-- title:
--   BN: M eq elim C0 add extend
-- statement:
--   The BN construction uses the M eq elim C0 add extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2247-L2253
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2247-L2253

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

theorem BN.M_eq_elimC0_add_extend (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) :
    M (Xconfig s t ρ x) =
      elimC0 s t ρ x + extendByZeroT (k := k) (elimSchurR s t ρ x) := by sorry
