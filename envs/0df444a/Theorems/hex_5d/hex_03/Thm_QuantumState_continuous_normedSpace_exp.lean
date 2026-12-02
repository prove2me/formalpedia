-- Prove2me | Theorems.hex_5d.hex_03.Thm_QuantumState_continuous_normedSpace_exp
-- name    : QuantumState.continuous_normedSpace_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:35.814178+00:00
-- url     : https://prove2.me/theorems/5d036025-008b-5b65-9f09-241d80988f87
-- title:
--   Quantum State: continuous normed Space exp
-- statement:
--   The Banach-algebra exponential is continuous on `ℋ →L[ℂ] ℋ` (via the field `ℝ`).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L120-L124
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L120-L124

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
set_option autoImplicit true
open QuantumState
universe v
variable {ℋ : Type v} [Qudit ℋ]

theorem QuantumState.continuous_normedSpace_exp :
    Continuous (NormedSpace.exp : B ℋ → B ℋ) := by sorry
