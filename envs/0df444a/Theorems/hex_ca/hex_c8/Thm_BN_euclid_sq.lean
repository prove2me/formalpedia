-- Prove2me | Theorems.hex_ca.hex_c8.Thm_BN_euclid_sq
-- name    : BN.euclid_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:49:10.066496+00:00
-- url     : https://prove2.me/theorems/cac8da26-d4d9-5465-973b-b44b12a9d68d
-- title:
--   BN: euclid sq
-- statement:
--   The BN construction uses the euclid sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L58-L59
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L58-L59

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

theorem BN.euclid_sq (w : Fin 2 → ℝ) : euclid w ^ 2 = w ⬝ᵥ w := by sorry
