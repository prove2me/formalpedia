-- Prove2me | Theorems.hex_ac.hex_31.Thm_QEC_Distillation_traceNorm_tensor_right_resource_le
-- name    : QEC.Distillation.traceNorm_tensor_right_resource_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T21:31:36.933525+00:00
-- url     : https://prove2.me/theorems/ac317c64-b398-47c4-944b-964def8fd988
-- title:
--   Distillation: trace Norm tensor right resource le
-- statement:
--   Tensoring on a fixed data density is a concrete CPTP preparation followed
--   by a factor swap, and hence cannot increase the trace norm of a self-adjoint
--   resource difference.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L1115-L1156
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L1115-L1156

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
open AdaptiveIdealClifford PhaseInjection

theorem QEC.Distillation.traceNorm_tensor_right_resource_le
    (data resource ideal : DensityOperator QubitSpace) :
    traceNorm
      (TensorProduct.map data.toOperator resource.toOperator -
        TensorProduct.map data.toOperator ideal.toOperator) ≤
      traceNorm (resource.toOperator - ideal.toOperator) := by sorry
