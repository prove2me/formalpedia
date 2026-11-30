-- Prove2me | Theorems.hex_bb.hex_d7.Thm_QEC_Distillation_HH18Parameterized_routedDepthScheduleActualOutputError_le_targetError
-- name    : QEC.Distillation.HH18Parameterized.routedDepthScheduleActualOutputError_le_targetError
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T20:13:13.5694+00:00
-- url     : https://prove2.me/theorems/bbd70f8e-7b5c-4eeb-a1a0-3c6d6127b76b
-- title:
--   HH18 Parameterized: routed Depth Schedule Actual Output Error le target Error
-- statement:
--   The finite maximum of actual routed physical rates is separately bounded
--   by the distance-power schedule target.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Schedule.lean#L188-L204
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Schedule.lean#L188-L204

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

theorem QEC.Distillation.HH18Parameterized.routedDepthScheduleActualOutputError_le_targetError {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : routedDepthInitialSmallDomain w r m epsilon)
    (depth : Nat) :
    routedDepthScheduleActualOutputError h hdegree epsilon hsmall depth ≤
      routedDepthScheduleTargetError w r m epsilon depth := by sorry
