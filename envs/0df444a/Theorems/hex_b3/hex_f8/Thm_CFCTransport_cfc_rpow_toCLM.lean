-- Prove2me | Theorems.hex_b3.hex_f8.Thm_CFCTransport_cfc_rpow_toCLM
-- name    : CFCTransport.cfc_rpow_toCLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:30.899136+00:00
-- url     : https://prove2.me/theorems/b3f8e71d-58f3-51f3-a8f8-3b5fbf4d6754
-- title:
--   CFCTransport: cfc rpow to CLM
-- statement:
--   The totalized real-power CFC commutes with the canonical operator equivalence.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCTransport.lean#L50-L82
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCTransport.lean#L50-L82

import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
set_option autoImplicit true
open CFCTransport
open QuantumState
universe u

theorem CFCTransport.cfc_rpow_toCLM {ℋ : Type u} [Qudit ℋ] (X : L ℋ) (p : ℝ) :
    (CFC.rpow X p).toContinuousLinearMap = CFC.rpow X.toContinuousLinearMap p := by sorry
