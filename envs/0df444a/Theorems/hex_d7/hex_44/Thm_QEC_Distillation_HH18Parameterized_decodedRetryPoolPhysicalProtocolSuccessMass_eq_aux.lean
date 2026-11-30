-- Prove2me | Theorems.hex_d7.hex_44.Thm_QEC_Distillation_HH18Parameterized_decodedRetryPoolPhysicalProtocolSuccessMass_eq_aux
-- name    : QEC.Distillation.HH18Parameterized.decodedRetryPoolPhysicalProtocolSuccessMass_eq_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T20:25:57.992689+00:00
-- url     : https://prove2.me/theorems/d744f200-f864-4756-b2e7-ece09cf7684f
-- title:
--   HH18 Parameterized: decoded Retry Pool Physical Protocol Success Mass eq aux
-- statement:
--   The public terminal success mass is exactly the successful-prefix mass at
--   the last bounded physical stage.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Physical/SuccessMassRecurrence.lean#L359-L367
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Physical/SuccessMassRecurrence.lean#L359-L367

import Definitions.hex_1a.hex_55.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_BornMass
import Definitions.hex_7d.hex_e0.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Successor_BranchProduct
import Definitions.hex_6d.hex_51.Def_QEC_Semantics_Instruments_Tensor_MarginalBornMass
import Definitions.hex_1b.hex_8e.Def_QEC_Semantics_Instruments_TensorPower_BranchOperator
import Definitions.hex_ed.hex_73.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_SuccessMassRecurrence
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.FiniteInstrument
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Parameterized.instPhysicalSuccessMassRecurrenceClassicalDecidable
attribute [local instance] QEC.Distillation.HH18Parameterized.instPhysicalSuccessMassRecurrenceClassicalDecidable

theorem QEC.Distillation.HH18Parameterized.decodedRetryPoolPhysicalProtocolSuccessMass_eq_aux
    {w r m : Nat} (h : Admissible w r m) (hdegree : 3 * r < m)
    (z q : Nat) (hz : 0 < z)
    (rho : DensityOperator (decodedRetryPoolProtocolRootInputCarrier m w z q hz)) :
    decodedRetryPoolPhysicalProtocolSuccessMass h hdegree z q hz rho =
      decodedRetryPoolProtocolSuccessfulRoutingMassAux
        h hdegree z q hz (z - 1) (by omega) rho := by sorry
