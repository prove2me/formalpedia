-- Prove2me | Theorems.hex_8f.hex_78.Thm_BN_euclid_inner_nonneg
-- name    : BN.euclid_inner_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:39:18.50211+00:00
-- url     : https://prove2.me/theorems/8f78d72b-e06f-556b-8cd5-8d91e8ef390e
-- title:
--   BN: euclid inner nonneg
-- statement:
--   The BN construction uses the euclid inner nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L52-L53
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L52-L53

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

theorem BN.euclid_inner_nonneg (w : Fin 2 → ℝ) : 0 ≤ w ⬝ᵥ w := by sorry
