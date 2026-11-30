-- Prove2me | Theorems.hex_70.hex_a6.Thm_BN_schurComplementEntry_one_div
-- name    : BN.schurComplementEntry_one_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:22:20.397995+00:00
-- url     : https://prove2.me/theorems/70a6eb05-947d-53e1-8fc9-1a5d60529f61
-- title:
--   BN: schur Complement Entry one div
-- statement:
--   Singleton Schur residual as the rank-one update `A α j - A α q * A q j / A q q`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L163-L172
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L163-L172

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

theorem BN.schurComplementEntry_one_div (A : Matrix ι ι ℝ) (q α j : ι) (hq : A q q ≠ 0) :
    schurComplementEntry A (fun _ : Fin 1 ↦ q) α j =
      A α j - A α q * A q j / A q q := by sorry
