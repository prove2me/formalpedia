-- Prove2me | Theorems.hex_da.hex_b5.Thm_BN_schurComplementEntry_eq_of_col
-- name    : BN.schurComplementEntry_eq_of_col
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:44:42.657033+00:00
-- url     : https://prove2.me/theorems/dab5f833-b81c-4f49-b1af-0d8bb6ef4e3b
-- title:
--   BN: schur Complement Entry eq of col
-- statement:
--   A vanishing eliminated column leaves the residual equal to the original entry.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L133-L139
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L133-L139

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

theorem BN.schurComplementEntry_eq_of_col (A : Matrix ι ι ℝ) (e : Fin r → ι) {α j : ι}
    (h : ∀ i, A (e i) j = 0) :
    schurComplementEntry A e α j = A α j := by sorry
