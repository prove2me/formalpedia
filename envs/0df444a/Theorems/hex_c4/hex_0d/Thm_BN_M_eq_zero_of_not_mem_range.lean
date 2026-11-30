-- Prove2me | Theorems.hex_c4.hex_0d.Thm_BN_M_eq_zero_of_not_mem_range
-- name    : BN.M_eq_zero_of_not_mem_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:12:03.725124+00:00
-- url     : https://prove2.me/theorems/c40d72ca-e6d9-5e18-85ba-aa89f231533d
-- title:
--   BN: M eq zero of not mem range
-- statement:
--   The BN construction uses the M eq zero of not mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L458-L465
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L458-L465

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

theorem BN.M_eq_zero_of_not_mem_range {ι : Type*} [Fintype ι]
    {X : Matrix n n ℝ} (hX : X.IsSymm) {e : ι → n}
    (hzero : ∀ i, i ∉ Set.range e → ∀ j, X i j = 0)
    {i : n} (hi : i ∉ Set.range e) (j : n) :
    M X i j = 0 := by sorry
