-- Prove2me | Theorems.hex_68.hex_68.Thm_BN_elimEE_mulVec_none
-- name    : BN.elimEE_mulVec_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:25:52.792659+00:00
-- url     : https://prove2.me/theorems/686882f9-5e72-5cfb-a33e-c3c0ac62e8c9
-- title:
--   BN: elim EE mul Vec none
-- statement:
--   The BN construction uses the elim EE mul Vec none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1293-L1297
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1293-L1297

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

theorem BN.elimEE_mulVec_none (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (v : Option (Fin k) → ℝ) :
    (elimEE s t ρ x *ᵥ v) none =
      M (Xconfig s t ρ x) idxZ0 idxZ0 * v none := by sorry
