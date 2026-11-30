-- Prove2me | Theorems.hex_a8.hex_3f.Thm_BN_det_elimGramZY_submatrix_factor
-- name    : BN.det_elimGramZY_submatrix_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:13:50.630502+00:00
-- url     : https://prove2.me/theorems/a83f0da5-7745-5ebd-bb7c-aa0bf29ff558
-- title:
--   BN: det elim Gram ZY submatrix factor
-- statement:
--   The BN construction uses the det elim Gram ZY submatrix factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L996-L1019
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L996-L1019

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

theorem BN.det_elimGramZY_submatrix_factor (s t : Fin k → ℝ) (ρval xval : ℝ)
    {m : ℕ} (e : Fin m → Fin k) (jidx : Fin k) (S : Finset (Fin m.succ)) :
    ((elimGramZY s t ρval xval e jidx).submatrix
        (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ) Subtype.val).det =
      (∏ i : {x // x ∈ Sᶜ},
          if i.val = Fin.last m then ρval else s (elimSnoc e jidx i.val)) *
        (∏ i : {x // x ∈ Sᶜ}, s (elimSnoc e jidx i.val)) *
          ((elimKernelMinorZY t xval e jidx).submatrix
            (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ) Subtype.val).det := by sorry
