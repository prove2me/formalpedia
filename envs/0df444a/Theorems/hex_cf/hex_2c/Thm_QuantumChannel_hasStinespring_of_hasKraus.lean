-- Prove2me | Theorems.hex_cf.hex_2c.Thm_QuantumChannel_hasStinespring_of_hasKraus
-- name    : QuantumChannel.hasStinespring_of_hasKraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:30.663736+00:00
-- url     : https://prove2.me/theorems/cf2c973f-daef-5cec-98f8-cccddf062619
-- title:
--   Quantum Channel: has Stinespring of has Kraus
-- statement:
--   The Quantum Channel construction uses the has Stinespring of has Kraus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L240-L247
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L240-L247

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

theorem QuantumChannel.hasStinespring_of_hasKraus
    (Φ : T ℋ₁ ℋ₂) :
    HasKraus Φ → HasStinespring Φ := by sorry
