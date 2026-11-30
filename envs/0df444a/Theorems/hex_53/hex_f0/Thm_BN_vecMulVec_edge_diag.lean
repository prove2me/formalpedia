-- Prove2me | Theorems.hex_53.hex_f0.Thm_BN_vecMulVec_edge_diag
-- name    : BN.vecMulVec_edge_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:54:17.799744+00:00
-- url     : https://prove2.me/theorems/53f028be-59de-5cbf-861b-05859e8da962
-- title:
--   BN: vec Mul Vec edge diag
-- statement:
--   The BN construction uses the vec Mul Vec edge diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L327-L340
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L327-L340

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

theorem BN.vecMulVec_edge_diag (p q i : n) :
    vecMulVec (e p - e q) (e p - e q) i i =
      if p ≠ q ∧ (p = i ∨ q = i) then (1 : ℝ) else 0 := by sorry
