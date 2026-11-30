-- Prove2me | Theorems.hex_ae.hex_12.Thm_BN_det_elimKernelMinorZY_compl_nonneg
-- name    : BN.det_elimKernelMinorZY_compl_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:16:22.441+00:00
-- url     : https://prove2.me/theorems/ae12139a-f383-564b-9ef1-64255b1ef4e9
-- title:
--   BN: det elim Kernel Minor ZY compl nonneg
-- statement:
--   EL10: complementary leftover of a `y`-row kernel minor is nonnegative.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1022-L1052
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1022-L1052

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

theorem BN.det_elimKernelMinorZY_compl_nonneg (t : Fin k → ℝ)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (xval : ℝ) (hx : 0 ≤ xval) {m : ℕ} {e : Fin m → Fin k}
    (he : Monotone e) {jidx : Fin k} (hj : ∀ i, e i ≤ jidx)
    (S : Finset (Fin m.succ)) :
    0 ≤ ((elimKernelMinorZY t xval e jidx).submatrix
      (Subtype.val : {x // x ∈ Sᶜ} → Fin m.succ) Subtype.val).det := by sorry
