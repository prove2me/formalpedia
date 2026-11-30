-- Prove2me | Theorems.hex_cf.hex_b6.Thm_BN_elimEEInv_mulVec
-- name    : BN.elimEEInv_mulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:03:05.269439+00:00
-- url     : https://prove2.me/theorems/cfb619c0-f599-5f49-ba68-a3f48ecd8004
-- title:
--   BN: elim EEInv mul Vec
-- statement:
--   The BN construction uses the elim EEInv mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1652-L1666
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1652-L1666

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

theorem BN.elimEEInv_mulVec (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (v : Option (Fin k) → ℝ) :
    elimEEInv s t ρ x *ᵥ v =
      fun a =>
        match a with
        | none => (M (Xconfig s t ρ x) idxZ0 idxZ0)⁻¹ * v none
        | some i =>
            (((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p)))⁻¹ *ᵥ
              fun h => v (some h)) i := by sorry
