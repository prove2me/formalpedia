-- Prove2me | Theorems.hex_ce.hex_55.Thm_BN_det_elimKernelZZ_compl_nonneg
-- name    : BN.det_elimKernelZZ_compl_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:12:18.92624+00:00
-- url     : https://prove2.me/theorems/ce55feff-5a58-596f-8844-d3edba37b593
-- title:
--   BN: det elim Kernel ZZ compl nonneg
-- statement:
--   EL10: complementary leftover of a `z`-`z` kernel minor is nonnegative.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L905-L927
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L905-L927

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

theorem BN.det_elimKernelZZ_compl_nonneg (t : Fin k → ℝ)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    {m : ℕ} {e : Fin m → Fin k} (he : StrictMono e)
    {αidx jidx : Fin k} (hα : ∀ i, e i < αidx) (hj : ∀ i, e i < jidx)
    (S : Finset (Fin m.succ)) :
    0 ≤ ((elimKernelZZ t).submatrix
      (elimSnoc e αidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))
      (elimSnoc e jidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))).det := by sorry
