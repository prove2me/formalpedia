-- Prove2me | Theorems.hex_7a.hex_95.Thm_BN_gram_eq_zero_of_right
-- name    : BN.gram_eq_zero_of_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:22:12.15822+00:00
-- url     : https://prove2.me/theorems/7a95b208-88b9-5d1a-b4dc-477a189726a2
-- title:
--   BN: gram eq zero of right
-- statement:
--   The BN construction uses the gram eq zero of right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L306-L308
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L306-L308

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

theorem BN.gram_eq_zero_of_right {z : n → Fin 2 → ℝ} {j : n} (hj : z j = 0) (i : n) :
    gram z i j = 0 := by sorry
