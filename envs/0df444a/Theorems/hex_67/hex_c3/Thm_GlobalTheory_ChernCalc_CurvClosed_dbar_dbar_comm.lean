-- Prove2me | Theorems.hex_67.hex_c3.Thm_GlobalTheory_ChernCalc_CurvClosed_dbar_dbar_comm
-- name    : GlobalTheory.ChernCalc.CurvClosed.dbar_dbar_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:15:47.058186+00:00
-- url     : https://prove2.me/theorems/67c39c3f-988e-56e5-bba2-6ddb4d604a7c
-- title:
--   Curv Closed: dbar dbar comm
-- statement:
--   The Curv Closed construction uses the dbar dbar comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarCurvatureMatrixEvenFormsEqZero.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarCurvatureMatrixEvenFormsEqZero.lean#L17-L32

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPullbackHolomorphicZero
import Definitions.hex_84.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCurvatureMatrixEvenFormsEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.CurvClosed

theorem GlobalTheory.ChernCalc.CurvClosed.dbar_dbar_comm {n : ℕ} {u : V n → ℂ} {z : V n} (hu : ContDiffAt ℝ 2 u z) (v w : V n) :
    dbar (fun x => dbar u x w) z v = dbar (fun x => dbar u x v) z w := by sorry
