-- Prove2me | Theorems.hex_5f.hex_83.Thm_BN_MX_zBlock_eq
-- name    : BN.MX_zBlock_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:53:06.97831+00:00
-- url     : https://prove2.me/theorems/5f83f60f-2761-509e-8353-84fa7a7781e2
-- title:
--   BN: MX z Block eq
-- statement:
--   EL03: the principal `z`-block is a Gram matrix plus `diagonal (s i * d i)`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L254-L261
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L254-L261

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

theorem BN.MX_zBlock_eq (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) :
    (M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p)) =
      (of fun i h ↦ (zVec s t i ⬝ᵥ zVec s t h) ^ 2) +
        diagonal fun i ↦ s i * configD t ρ x i := by sorry
