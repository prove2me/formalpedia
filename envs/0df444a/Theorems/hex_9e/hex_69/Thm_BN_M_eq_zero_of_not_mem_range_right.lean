-- Prove2me | Theorems.hex_9e.hex_69.Thm_BN_M_eq_zero_of_not_mem_range_right
-- name    : BN.M_eq_zero_of_not_mem_range_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:28:20.691996+00:00
-- url     : https://prove2.me/theorems/9e69e29e-fcf4-525a-84d0-512d57756020
-- title:
--   BN: M eq zero of not mem range right
-- statement:
--   The BN construction uses the M eq zero of not mem range right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L467-L474
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L467-L474

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.M_eq_zero_of_not_mem_range_right {ι : Type*} [Fintype ι]
    {X : Matrix n n ℝ} (hX : X.IsSymm) {e : ι → n}
    (hzero : ∀ i, i ∉ Set.range e → ∀ j, X i j = 0)
    {j : n} (hj : j ∉ Set.range e) (i : n) :
    M X i j = 0 := by sorry
