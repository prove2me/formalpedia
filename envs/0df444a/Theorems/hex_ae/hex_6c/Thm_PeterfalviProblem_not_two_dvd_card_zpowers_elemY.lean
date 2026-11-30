-- Prove2me | Theorems.hex_ae.hex_6c.Thm_PeterfalviProblem_not_two_dvd_card_zpowers_elemY
-- name    : PeterfalviProblem.not_two_dvd_card_zpowers_elemY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:44:40.4776+00:00
-- url     : https://prove2.me/theorems/ae6cac83-69ad-4a72-a546-3615fe60d3c9
-- title:
--   Peterfalvi Problem: not two dvd card zpowers elem Y
-- statement:
--   The subgroup `Q = ⟨y⟩` has order `3`, which is prime to `p = 2`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L410-L413
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L410-L413

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise

theorem PeterfalviProblem.not_two_dvd_card_zpowers_elemY (q : ℕ) :
    ¬ 2 ∣ Nat.card (Subgroup.zpowers (SL2.elemY (F := GaloisField 2 q))) := by sorry
