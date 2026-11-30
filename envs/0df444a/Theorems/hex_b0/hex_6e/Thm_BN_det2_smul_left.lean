-- Prove2me | Theorems.hex_b0.hex_6e.Thm_BN_det2_smul_left
-- name    : BN.det2_smul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:07:31.080316+00:00
-- url     : https://prove2.me/theorems/b06e5e3e-9d6b-5a18-a82d-7d0afaa38a6c
-- title:
--   BN: det2 smul left
-- statement:
--   The BN construction uses the det2 smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L89-L91
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L89-L91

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

theorem BN.det2_smul_left (c : ℝ) (u v : Fin 2 → ℝ) : det2 (c • u) v = c * det2 u v := by sorry
