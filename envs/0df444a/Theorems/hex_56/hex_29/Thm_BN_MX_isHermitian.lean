-- Prove2me | Theorems.hex_56.hex_29.Thm_BN_MX_isHermitian
-- name    : BN.MX_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:59:04.187726+00:00
-- url     : https://prove2.me/theorems/56290734-c1ce-5996-86f7-8068c9dba6d0
-- title:
--   BN: MX is Hermitian
-- statement:
--   The BN construction uses the MX is Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1217-L1219
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1217-L1219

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

theorem BN.MX_isHermitian (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    (M (Xconfig s t ρ x)).IsHermitian := by sorry
