-- Prove2me | Theorems.hex_63.hex_5d.Thm_BN_det_elimGramZZ_submatrix_factor
-- name    : BN.det_elimGramZZ_submatrix_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:05:42.043209+00:00
-- url     : https://prove2.me/theorems/635de272-91c9-51a1-a539-e48ec1a10df3
-- title:
--   BN: det elim Gram ZZ submatrix factor
-- statement:
--   EL06: the same factoring on a complementary leftover of the `z`-`z` Gram.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L701-L723
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L701-L723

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

theorem BN.det_elimGramZZ_submatrix_factor (s t : Fin k → ℝ) {m : ℕ}
    (e : Fin m → Fin k) (αidx jidx : Fin k) (S : Finset (Fin m.succ)) :
    ((elimGramZZ s t e αidx jidx).submatrix
        (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ) Subtype.val).det =
      (∏ i : {x // x ∈ Sᶜ}, s (elimSnoc e αidx i.val)) *
        (∏ i : {x // x ∈ Sᶜ}, s (elimSnoc e jidx i.val)) *
          ((elimKernelZZ t).submatrix
            (elimSnoc e αidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))
            (elimSnoc e jidx ∘ (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ))).det := by sorry
