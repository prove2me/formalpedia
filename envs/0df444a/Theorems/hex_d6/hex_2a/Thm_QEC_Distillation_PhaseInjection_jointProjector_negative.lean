-- Prove2me | Theorems.hex_d6.hex_2a.Thm_QEC_Distillation_PhaseInjection_jointProjector_negative
-- name    : QEC.Distillation.PhaseInjection.jointProjector_negative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:22:09.265168+00:00
-- url     : https://prove2.me/theorems/d62ae6ee-c05b-4595-b45c-34f45dff49c2
-- title:
--   Phase Injection: joint Projector negative
-- statement:
--   The actual negative joint-syndrome projector is the existing odd projector.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Injection/PhaseInjection.lean#L103-L110
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Injection/PhaseInjection.lean#L103-L110

import Definitions.hex_1e.hex_af.Def_QEC_Distillation_Universality_AdaptiveIdealClifford
import Definitions.hex_1d.hex_ba.Def_QEC_Distillation_Universality_OneQubitPhase
import Definitions.hex_4b.hex_65.Def_QEC_Distillation_Injection_PhaseRetry
import Definitions.hex_c2.hex_c2.Def_QEC_Distillation_Injection_PhaseInjection
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.PhaseInjection
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open scoped TensorProduct

theorem QEC.Distillation.PhaseInjection.jointProjector_negative :
    jointStabilizerProjector zzMeasurement.checks zzMeasurement.commute negativeSyndrome =
      TwoQubit.zzOddProjector := by sorry
