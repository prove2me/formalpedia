-- Prove2me | Theorems.hex_54.hex_32.Thm_CFCTransport_cfc_log_toCLM
-- name    : CFCTransport.cfc_log_toCLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:36:58.39417+00:00
-- url     : https://prove2.me/theorems/543295f6-e394-5b30-a414-20191d0b79d1
-- title:
--   CFCTransport: cfc log to CLM
-- statement:
--   The totalized logarithmic CFC commutes with the canonical operator equivalence.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCTransport.lean#L19-L47
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCTransport.lean#L19-L47

import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
set_option autoImplicit true
open CFCTransport
open QuantumState
universe u

theorem CFCTransport.cfc_log_toCLM {ℋ : Type u} [Qudit ℋ] (X : L ℋ) :
    (CFC.log X).toContinuousLinearMap = CFC.log X.toContinuousLinearMap := by sorry
