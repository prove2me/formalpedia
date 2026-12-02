-- Prove2me | Theorems.hex_a7.hex_a7.Thm_QuantumChannel_isPositiveMap_of_hasRankKraus
-- name    : QuantumChannel.isPositiveMap_of_hasRankKraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:28.808813+00:00
-- url     : https://prove2.me/theorems/a7a76486-2a7a-5264-9c08-d4727d161ecf
-- title:
--   Quantum Channel: is Positive Map of has Rank Kraus
-- statement:
--   The Quantum Channel construction uses the is Positive Map of has Rank Kraus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L181-L185
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L181-L185

import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.isPositiveMap_of_hasRankKraus
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    HasRankKraus b Φ → IsPositiveMap Φ := by sorry
