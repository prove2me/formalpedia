-- Prove2me | Theorems.hex_b5.hex_ba.Thm_BN_schurComplementEntry_eq_of_row
-- name    : BN.schurComplementEntry_eq_of_row
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:42:13.749786+00:00
-- url     : https://prove2.me/theorems/b5ba20da-5379-54f7-8cb2-89768e2ace06
-- title:
--   BN: schur Complement Entry eq of row
-- statement:
--   A vanishing eliminated row leaves the residual equal to the original entry.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L127-L130
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L127-L130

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

theorem BN.schurComplementEntry_eq_of_row (A : Matrix ι ι ℝ) (e : Fin r → ι) {α j : ι}
    (h : ∀ i, A α (e i) = 0) :
    schurComplementEntry A e α j = A α j := by sorry
