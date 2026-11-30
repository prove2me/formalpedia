-- Prove2me | Theorems.hex_88.hex_cd.Thm_BN_not_mem_configLeft_of_z0
-- name    : BN.not_mem_configLeft_of_z0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:20:25.236627+00:00
-- url     : https://prove2.me/theorems/88cde925-dedb-5064-819e-531de98aac83
-- title:
--   BN: not mem config Left of z0
-- statement:
--   The BN construction uses the not mem config Left of z0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L612-L614
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L612-L614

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

theorem BN.not_mem_configLeft_of_z0 {z : n → Fin 2 → ℝ} {i0 : n}
    (hz0 : z i0 = z0) : i0 ∉ configLeft z := by sorry
