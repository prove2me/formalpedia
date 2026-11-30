-- Prove2me | Theorems.hex_89.hex_58.Thm_BN_det2_add_right
-- name    : BN.det2_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:28:21.257508+00:00
-- url     : https://prove2.me/theorems/8958d5d7-9796-528e-b9ea-a677de7310c6
-- title:
--   BN: det2 add right
-- statement:
--   The BN construction uses the det2 add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L927-L929
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L927-L929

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
set_option maxHeartbeats 400000

theorem BN.det2_add_right (u x y : Fin 2 → ℝ) : det2 u (x + y) = det2 u x + det2 u y := by sorry
