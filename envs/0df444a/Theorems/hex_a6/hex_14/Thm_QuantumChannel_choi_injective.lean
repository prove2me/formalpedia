-- Prove2me | Theorems.hex_a6.hex_14.Thm_QuantumChannel_choi_injective
-- name    : QuantumChannel.choi_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:46.846791+00:00
-- url     : https://prove2.me/theorems/a614fc51-a5d6-508a-8427-6f45e7482201
-- title:
--   Quantum Channel: choi injective
-- statement:
--   The Quantum Channel construction uses the choi injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L172-L185
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L172-L185

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.choi_injective
    (b : Module.Basis ι ℂ ℋ₁) :
    Function.Injective (choi b : T ℋ₁ ℋ₂ → L (ℋ₂ ⊗[ℂ] ℋ₁)) := by sorry
