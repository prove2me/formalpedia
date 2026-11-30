-- Prove2me | Theorems.hex_bf.hex_0f.Thm_BN_schurComplementEntry_z_later_nonneg
-- name    : BN.schurComplementEntry_z_later_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:20:38.314734+00:00
-- url     : https://prove2.me/theorems/bf0fa36a-702c-5182-8be2-8363c9365853
-- title:
--   BN: schur Complement Entry z later nonneg
-- statement:
--   EL11: residual of a later `z`-index against a leading `z`-pivot is `≥ 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1136-L1162
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1136-L1162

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
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.schurComplementEntry_z_later_nonneg (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} (hm : m ≤ k) {j α : Fin k} (hj : m ≤ j.val) (hα : m ≤ α.val)
    (hαj : α ≠ j) :
    0 ≤ schurComplementEntry
      ((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p)))
      (Fin.castLE hm) α j := by sorry
