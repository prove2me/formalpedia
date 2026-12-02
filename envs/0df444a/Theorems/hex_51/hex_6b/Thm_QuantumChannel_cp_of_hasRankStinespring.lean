-- Prove2me | Theorems.hex_51.hex_6b.Thm_QuantumChannel_cp_of_hasRankStinespring
-- name    : QuantumChannel.cp_of_hasRankStinespring
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:43:19.353171+00:00
-- url     : https://prove2.me/theorems/516b7d09-1e58-58ad-bcf2-1320601b8bab
-- title:
--   Quantum Channel: cp of has Rank Stinespring
-- statement:
--   The Quantum Channel construction uses the cp of has Rank Stinespring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L380-L384
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L380-L384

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

theorem QuantumChannel.cp_of_hasRankStinespring
    (b : Module.Basis ι ℂ ℋ₁) (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    HasRankStinespring b Φ → IsCompletelyPositive Φ := by sorry
