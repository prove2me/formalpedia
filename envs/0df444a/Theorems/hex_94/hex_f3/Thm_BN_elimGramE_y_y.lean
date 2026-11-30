-- Prove2me | Theorems.hex_94.hex_f3.Thm_BN_elimGramE_y_y
-- name    : BN.elimGramE_y_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:22:44.292521+00:00
-- url     : https://prove2.me/theorems/94f3373a-1f8f-5ecc-85c1-31e80873c65e
-- title:
--   BN: elim Gram E y y
-- statement:
--   The BN construction uses the elim Gram E y y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2098-L2110
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2098-L2110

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

theorem BN.elimGramE_y_y (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) (j ℓ : Fin p) :
    elimGramE s t ρ x (idxY j) (idxY ℓ) =
      (elimTE s t ρ x * (elimEE s t ρ x)⁻¹ * elimET s t ρ x) j ℓ := by sorry
