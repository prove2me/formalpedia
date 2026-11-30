-- Prove2me | Theorems.hex_cd.hex_e6.Thm_QEC_Distillation_HH18Parameterized_routedDepthSchedule_distancePow_mul_logGrowthBase_eq_log
-- name    : QEC.Distillation.HH18Parameterized.routedDepthSchedule_distancePow_mul_logGrowthBase_eq_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T19:51:38.657203+00:00
-- url     : https://prove2.me/theorems/cde6efe0-da75-4287-9b1f-3a84a43075ed
-- title:
--   HH18 Parameterized: routed Depth Schedule distance Pow mul log Growth Base eq log
-- statement:
--   The exact distance-power target turns the depth exponent times the
--   initial log-growth base into the logarithm of its reciprocal.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Schedule.lean#L449-L462
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Schedule.lean#L449-L462

import Definitions.hex_ea.hex_12.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_PathYield
import Definitions.hex_ca.hex_eb.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Schedule
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
attribute [local instance 100] Fintype.ofFinite

theorem QEC.Distillation.HH18Parameterized.routedDepthSchedule_distancePow_mul_logGrowthBase_eq_log
    {w r m : Nat} (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hepsilon : 0 < epsilon.1) (depth : Nat) :
    (codeDistance r w : ℝ) ^ depth *
        routedDepthScheduleLogGrowthBase w r m epsilon =
      Real.log (1 / routedDepthScheduleTargetError w r m epsilon depth) := by sorry
