-- Prove2me | Theorems.hex_ca.hex_ad.Thm_QuantumChannel_choiPositive_of_cp
-- name    : QuantumChannel.choiPositive_of_cp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:45.206917+00:00
-- url     : https://prove2.me/theorems/caad079c-5b77-56f8-b044-0efe52e58fa4
-- title:
--   Quantum Channel: choi Positive of cp
-- statement:
--   The Quantum Channel construction uses the choi Positive of cp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L328-L332
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L328-L332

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

theorem QuantumChannel.choiPositive_of_cp
    (b : Module.Basis ι ℂ ℋ₁) (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    IsCompletelyPositive Φ → ChoiPositive b Φ := by sorry
