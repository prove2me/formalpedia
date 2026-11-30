-- Prove2me | Theorems.hex_b6.hex_ba.Thm_BN_hadamard_vecMulVec
-- name    : BN.hadamard_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:03:20.442621+00:00
-- url     : https://prove2.me/theorems/b6ba8794-f003-5b3a-8602-954ea40423f4
-- title:
--   BN: hadamard vec Mul Vec
-- statement:
--   The BN construction uses the hadamard vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L249-L253
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L249-L253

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

theorem BN.hadamard_vecMulVec (p q : n → ℝ) :
    vecMulVec p p ⊙ vecMulVec q q = vecMulVec (p * q) (p * q) := by sorry
