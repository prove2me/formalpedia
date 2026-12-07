-- Prove2me | Theorems.hex_69.hex_a3.Thm_GlobalTheory_CxForm_PullClosed_analyticOnNhd_of_holo
-- name    : GlobalTheory.CxForm.PullClosed.analyticOnNhd_of_holo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:21:24.177614+00:00
-- url     : https://prove2.me/theorems/69a33cd2-03b5-52b1-8a2f-031640512cbc
-- title:
--   Pull Closed: analytic On Nhd of holo
-- statement:
--   The Pull Closed construction uses the analytic On Nhd of holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPullbackHolomorphicZero.lean#L99-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPullbackHolomorphicZero.lean#L99-L109

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPullbackHolomorphicZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.PullClosed
open GlobalTheory.CxForm.FormMul
variable {n m : ℕ}
open Set Filter Topology
open scoped ComplexConjugate ContDiff
set_option autoImplicit false
variable {n m : ℕ}

theorem GlobalTheory.CxForm.PullClosed.analyticOnNhd_of_holo {φ : _root_.ReciprocityTheory.L2DbarEstimates.V n → _root_.ReciprocityTheory.L2DbarEstimates.V m}
    {U : Set (_root_.ReciprocityTheory.L2DbarEstimates.V n)} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) :
    AnalyticOnNhd ℂ φ U := by sorry
