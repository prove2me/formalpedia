-- Prove2me | Theorems.hex_c3.hex_59.Thm_CFC_continuous_rpow_exponent
-- name    : CFC.continuous_rpow_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:26.503791+00:00
-- url     : https://prove2.me/theorems/c359c26d-0e9f-5b1d-8e8e-3c0d34607a6d
-- title:
--   CFC: continuous rpow exponent
-- statement:
--   `s ↦ a ^ s` is continuous (fixed strictly positive base `a`).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L79-L81
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L79-L81

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
set_option autoImplicit true
open CFC
open QuantumState
open scoped Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem CFC.continuous_rpow_exponent {a : B ℋ} (ha : IsStrictlyPositive a) :
    Continuous (fun s : ℝ => CFC.rpow a s) := by sorry
