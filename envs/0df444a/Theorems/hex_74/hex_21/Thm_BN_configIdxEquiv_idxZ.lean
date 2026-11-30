-- Prove2me | Theorems.hex_74.hex_21.Thm_BN_configIdxEquiv_idxZ
-- name    : BN.configIdxEquiv_idxZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:11:54.832896+00:00
-- url     : https://prove2.me/theorems/7421a4cb-2f6b-5d19-9699-6ab5a0cb351a
-- title:
--   BN: config Idx Equiv idx Z
-- statement:
--   The BN construction uses the config Idx Equiv idx Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1240-L1242
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1240-L1242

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

theorem BN.configIdxEquiv_idxZ (i : Fin k) :
    configIdxEquiv k p (idxZ (p := p) i) = Sum.inl (some i) := by sorry
