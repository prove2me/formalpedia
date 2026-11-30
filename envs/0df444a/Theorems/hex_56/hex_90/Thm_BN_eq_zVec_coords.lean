-- Prove2me | Theorems.hex_56.hex_90.Thm_BN_eq_zVec_coords
-- name    : BN.eq_zVec_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:19:45.671066+00:00
-- url     : https://prove2.me/theorems/56905cc9-2d0e-5013-a00c-ccc569367674
-- title:
--   BN: eq z Vec coords
-- statement:
--   The BN construction uses the eq z Vec coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L584-L592
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L584-L592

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

theorem BN.eq_zVec_coords {k : ℕ} (s t : Fin k → ℝ) (i : Fin k) {v : Fin 2 → ℝ}
    (h0 : v 0 < 0) (hs : s i = v 0 ^ 2) (ht : t i = v 1 / -v 0) :
    v = zVec s t i := by sorry
