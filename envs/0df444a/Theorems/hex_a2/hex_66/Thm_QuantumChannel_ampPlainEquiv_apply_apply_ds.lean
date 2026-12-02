-- Prove2me | Theorems.hex_a2.hex_66.Thm_QuantumChannel_ampPlainEquiv_apply_apply_ds
-- name    : QuantumChannel.ampPlainEquiv_apply_apply_ds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:36:15.807642+00:00
-- url     : https://prove2.me/theorems/a266d2dd-7e52-5b37-aba0-069856f18e05
-- title:
--   Quantum Channel: amp Plain Equiv apply apply ds
-- statement:
--   The Quantum Channel construction uses the amp Plain Equiv apply apply ds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L554-L560
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L554-L560

import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.ampPlainEquiv_apply_apply_ds
    (k : ℕ) (ℋ : Type*) [Qudit ℋ]
    (f : L (DS k ℋ)) (i j : Fin k) (x : ℋ) :
    ampPlainEquiv k ℋ f i j x = dsProj k ℋ i (f (dsIncl k ℋ j x)) := by sorry
