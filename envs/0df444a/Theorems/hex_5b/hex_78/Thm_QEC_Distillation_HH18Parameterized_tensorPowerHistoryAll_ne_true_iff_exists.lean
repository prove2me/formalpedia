-- Prove2me | Theorems.hex_5b.hex_78.Thm_QEC_Distillation_HH18Parameterized_tensorPowerHistoryAll_ne_true_iff_exists
-- name    : QEC.Distillation.HH18Parameterized.tensorPowerHistoryAll_ne_true_iff_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T20:19:55.502079+00:00
-- url     : https://prove2.me/theorems/5b7823e4-2a0a-4dab-a807-e46c2baeb417
-- title:
--   HH18 Parameterized: tensor Power History All ne true iff exists
-- statement:
--   Failure of the recursive Boolean conjunction is witnessed by one actual
--   tensor coordinate.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Physical/SuccessEvent.lean#L69-L85
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Physical/SuccessEvent.lean#L69-L85

import Definitions.hex_3d.hex_01.Def_QEC_Distillation_Core_FiniteInstrumentBinaryRun
import Definitions.hex_be.hex_c9.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_Protocol
import Definitions.hex_8a.hex_a5.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_SuccessEvent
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

theorem QEC.Distillation.HH18Parameterized.tensorPowerHistoryAll_ne_true_iff_exists {alpha : Type*}
    (predicate : alpha -> Bool) (attempts : Nat)
    (history : tensorPowerHistory alpha attempts) :
    tensorPowerHistoryAll predicate attempts history ≠ true ↔
      ∃ trial : Fin attempts,
        predicate (tensorPowerHistoryAt alpha attempts history trial) ≠ true := by sorry
