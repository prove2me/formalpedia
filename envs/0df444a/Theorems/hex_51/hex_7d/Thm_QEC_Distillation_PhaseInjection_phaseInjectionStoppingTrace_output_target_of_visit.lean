-- Prove2me | Theorems.hex_51.hex_7d.Thm_QEC_Distillation_PhaseInjection_phaseInjectionStoppingTrace_output_target_of_visit
-- name    : QEC.Distillation.PhaseInjection.phaseInjectionStoppingTrace_output_target_of_visit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:23:43.952916+00:00
-- url     : https://prove2.me/theorems/517d812f-0c49-4f9f-bb98-3daecf677983
-- title:
--   Phase Injection: phase Injection Stopping Trace output target of visit
-- statement:
--   A visited finite block trace stops at the target action on the concrete physical output.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Injection/PhaseInjection.lean#L1613-L1625
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Injection/PhaseInjection.lean#L1613-L1625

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

theorem QEC.Distillation.PhaseInjection.phaseInjectionStoppingTrace_output_target_of_visit {q blocks : Nat} [NeZero q]
    (target : ZMod q) (trace : PhaseRetry.BlockTrace q blocks)
    (psi : QubitSpace) (hpsi : ‖psi‖ = 1)
    (hvisit : PhaseRetry.traceVisitsTarget (0 : ZMod q) target blocks trace) :
    (phaseInjectionStoppingTrace (0 : ZMod q) target trace psi hpsi).1 =
      phaseInjectionHistoryGlobalPhase (phaseCycleAngle q)
        (stoppingHistory (0 : ZMod q) target (retryTraceCoins blocks trace)) •
          phaseCycleTargetAction q target psi := by sorry
