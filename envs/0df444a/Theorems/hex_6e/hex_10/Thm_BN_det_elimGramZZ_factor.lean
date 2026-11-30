-- Prove2me | Theorems.hex_6e.hex_10.Thm_BN_det_elimGramZZ_factor
-- name    : BN.det_elimGramZZ_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:39:29.772786+00:00
-- url     : https://prove2.me/theorems/6e109479-bb17-57d0-a4d2-ce3df970078a
-- title:
--   BN: det elim Gram ZZ factor
-- statement:
--   EL06: a `z`-`z` Gram block factors as `s`-row and `s`-column times the
--   unscaled kernel minor.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L691-L698
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L691-L698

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

theorem BN.det_elimGramZZ_factor (s t : Fin k → ℝ) {m : ℕ} (e : Fin m → Fin k)
    (αidx jidx : Fin k) :
    (elimGramZZ s t e αidx jidx).det =
      (∏ a, s (elimSnoc e αidx a)) * (∏ b, s (elimSnoc e jidx b)) *
        ((elimKernelZZ t).submatrix (elimSnoc e αidx) (elimSnoc e jidx)).det := by sorry
