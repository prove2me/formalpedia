-- Prove2me | Theorems.hex_90.hex_0e.Thm_BN_schurComplementEntry_eq_minor_div_det
-- name    : BN.schurComplementEntry_eq_minor_div_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:19:10.624471+00:00
-- url     : https://prove2.me/theorems/900e068d-ee10-5899-ae41-708c612357a0
-- title:
--   BN: schur Complement Entry eq minor div det
-- statement:
--   EL01: the residual after eliminating the principal block `A[I]` is a ratio of
--   minors. Injectivity of `e` and `α, j ∉ range e` record the elimination setup.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L98-L118
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L98-L118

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

theorem BN.schurComplementEntry_eq_minor_div_det (A : Matrix ι ι ℝ) (e : Fin r → ι)
    (_he : e.Injective) {α j : ι} (_hα : α ∉ Set.range e) (_hj : j ∉ Set.range e)
    (hdet : (A.submatrix e e).det ≠ 0) :
    schurComplementEntry A e α j =
      (A.submatrix (Fin.snoc e α) (Fin.snoc e j)).det / (A.submatrix e e).det := by sorry
