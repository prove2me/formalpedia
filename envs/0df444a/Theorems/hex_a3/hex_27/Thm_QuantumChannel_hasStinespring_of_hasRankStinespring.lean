-- Prove2me | Theorems.hex_a3.hex_27.Thm_QuantumChannel_hasStinespring_of_hasRankStinespring
-- name    : QuantumChannel.hasStinespring_of_hasRankStinespring
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:40.59952+00:00
-- url     : https://prove2.me/theorems/a32751b6-6e09-55bd-9b4e-0f32e09b6b83
-- title:
--   Quantum Channel: has Stinespring of has Rank Stinespring
-- statement:
--   The Quantum Channel construction uses the has Stinespring of has Rank Stinespring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L78-L82
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L78-L82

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

theorem QuantumChannel.hasStinespring_of_hasRankStinespring
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    HasRankStinespring b Φ → HasStinespring Φ := by sorry
