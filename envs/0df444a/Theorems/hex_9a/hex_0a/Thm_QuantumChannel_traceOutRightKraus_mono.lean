-- Prove2me | Theorems.hex_9a.hex_0a.Thm_QuantumChannel_traceOutRightKraus_mono
-- name    : QuantumChannel.traceOutRightKraus_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:42:53.008728+00:00
-- url     : https://prove2.me/theorems/9a0aa4e1-8fe5-5d8e-9d3a-f5dd2ad3957a
-- title:
--   Quantum Channel: trace Out Right Kraus mono
-- statement:
--   The bundled Kraus/Stinespring right-trace map is monotone for the operator order.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L221-L227
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L221-L227

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.traceOutRightKraus_mono
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂)) {X Y : L ℋ₁} (hXY : X ≤ Y) :
    krausSuperoperator A X ≤ krausSuperoperator A Y := by sorry
