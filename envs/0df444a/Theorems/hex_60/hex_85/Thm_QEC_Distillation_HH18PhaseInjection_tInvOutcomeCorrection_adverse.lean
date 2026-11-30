-- Prove2me | Theorems.hex_60.hex_85.Thm_QEC_Distillation_HH18PhaseInjection_tInvOutcomeCorrection_adverse
-- name    : QEC.Distillation.HH18PhaseInjection.tInvOutcomeCorrection_adverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T15:32:52.694071+00:00
-- url     : https://prove2.me/theorems/6085cade-823c-445e-8752-e1b5182b26cf
-- title:
--   HH18 Phase Injection: t Inv Outcome Correction adverse
-- statement:
--   The HH18 Phase Injection construction uses the t Inv Outcome Correction adverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Core/PhaseInjection.lean#L131-L134
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Core/PhaseInjection.lean#L131-L134

import Definitions.hex_73.hex_48.Def_QEC_Distillation_LowOverheadProtocol_Core_NoisyInput
import Definitions.hex_c2.hex_c2.Def_QEC_Distillation_Injection_PhaseInjection
import Definitions.hex_96.hex_a0.Def_QEC_Distillation_LowOverheadProtocol_Core_PhaseInjection
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18PhaseInjection
open Semantics Semantics.Qubit

theorem QEC.Distillation.HH18PhaseInjection.tInvOutcomeCorrection_adverse :
    tInvOutcomeCorrection false =
      OneQubitMagic.phaseShiftOperator (-Real.pi / 2) := by sorry

attribute [defeq] QEC.Distillation.HH18PhaseInjection.tInvOutcomeCorrection_adverse
