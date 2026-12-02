-- Prove2me | Theorems.hex_99.hex_38.Thm_QuantumChannel_hasRankStinespring_of_choiPositive
-- name    : QuantumChannel.hasRankStinespring_of_choiPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:42:59.33419+00:00
-- url     : https://prove2.me/theorems/99385977-0bc4-5206-9ce7-8da05cb0a849
-- title:
--   Quantum Channel: has Rank Stinespring of choi Positive
-- statement:
--   The Quantum Channel construction uses the has Rank Stinespring of choi Positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L273-L277
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L273-L277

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

theorem QuantumChannel.hasRankStinespring_of_choiPositive
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    ChoiPositive b Φ → HasRankStinespring b Φ := by sorry
