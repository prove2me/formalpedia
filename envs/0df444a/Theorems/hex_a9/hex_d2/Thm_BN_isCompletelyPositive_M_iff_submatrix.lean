-- Prove2me | Theorems.hex_a9.hex_d2.Thm_BN_isCompletelyPositive_M_iff_submatrix
-- name    : BN.isCompletelyPositive_M_iff_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:42:51.266164+00:00
-- url     : https://prove2.me/theorems/a9d28c44-299d-5ac9-a963-3597e358af2b
-- title:
--   BN: is Completely Positive M iff submatrix
-- statement:
--   **HP07.** Completely positivity of `M X` is unchanged by deleting zero
--   rows/columns along an injection.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L504-L522
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L504-L522

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.isCompletelyPositive_M_iff_submatrix {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {X : Matrix n n ℝ} (hX : X.IsSymm) {e : ι → n} (he : Function.Injective e)
    (hzero : ∀ i, i ∉ Set.range e → ∀ j, X i j = 0) :
    IsCompletelyPositive (M X) ↔ IsCompletelyPositive (M (X.submatrix e e)) := by sorry
