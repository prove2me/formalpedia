-- Prove2me | Theorems.hex_c6.hex_c4.Thm_BN_elimRes_succ
-- name    : BN.elimRes_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:10:26.306455+00:00
-- url     : https://prove2.me/theorems/c6c4e53d-5fe8-5216-87aa-6798536f4ab6
-- title:
--   BN: elim Res succ
-- statement:
--   The BN construction uses the elim Res succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1857-L1901
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1857-L1901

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

theorem BN.elimRes_succ (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    {m : ℕ} (hm : m + 1 ≤ k) (α : ConfigIdx k p) :
    elimRes s t ρ x ⟨m, Nat.lt_of_succ_le hm⟩ α =
      elimColZLead s t ρ x hm α (Fin.last m) -
        elimColZLead s t ρ x (Nat.le_of_succ_le hm) α ⬝ᵥ
          (elimZLead s t ρ x (Nat.le_of_succ_le hm))⁻¹ *ᵥ
            fun i => elimZLead s t ρ x hm i.castSucc (Fin.last m) := by sorry
