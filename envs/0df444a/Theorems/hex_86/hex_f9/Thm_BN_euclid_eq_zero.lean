-- Prove2me | Theorems.hex_86.hex_f9.Thm_BN_euclid_eq_zero
-- name    : BN.euclid_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:57:14.095859+00:00
-- url     : https://prove2.me/theorems/86f91393-4351-53c6-ba06-5b5bec202275
-- title:
--   BN: euclid eq zero
-- statement:
--   The BN construction uses the euclid eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L61-L62
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L61-L62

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

theorem BN.euclid_eq_zero (w : Fin 2 → ℝ) : euclid w = 0 ↔ w = 0 := by sorry
