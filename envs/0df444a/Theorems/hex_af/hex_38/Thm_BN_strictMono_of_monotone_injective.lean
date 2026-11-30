-- Prove2me | Theorems.hex_af.hex_38.Thm_BN_strictMono_of_monotone_injective
-- name    : BN.strictMono_of_monotone_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:52.277125+00:00
-- url     : https://prove2.me/theorems/af389db1-283a-5da2-b731-8ccf72dbfff6
-- title:
--   BN: strict Mono of monotone injective
-- statement:
--   A monotone injective map out of a linear order is strictly increasing.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L46-L49
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L46-L49

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]

theorem BN.strictMono_of_monotone_injective {α β : Type*}
    [LinearOrder α] [PartialOrder β] {f : α → β}
    (hmono : Monotone f) (hinj : Injective f) : StrictMono f := by sorry
