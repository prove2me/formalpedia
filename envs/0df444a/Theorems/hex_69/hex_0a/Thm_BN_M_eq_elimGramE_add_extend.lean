-- Prove2me | Theorems.hex_69.hex_0a.Thm_BN_M_eq_elimGramE_add_extend
-- name    : BN.M_eq_elimGramE_add_extend
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:22:53.768407+00:00
-- url     : https://prove2.me/theorems/690ab6b1-4441-59d5-9d56-85063a1247a3
-- title:
--   BN: M eq elim Gram E add extend
-- statement:
--   EL13: `M = C₀ + extendByZero R` with `R` the `T`-Schur complement of `E`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2113-L2245
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2113-L2245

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

theorem BN.M_eq_elimGramE_add_extend (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) :
    M (Xconfig s t ρ x) =
      elimGramE s t ρ x + extendByZeroT (k := k) (elimSchurR s t ρ x) := by sorry
