-- Prove2me | Theorems.hex_79.hex_66.Thm_QuantumChannel_cp_of_krausRep
-- name    : QuantumChannel.cp_of_krausRep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:36:27.69683+00:00
-- url     : https://prove2.me/theorems/79666548-d467-5b44-9099-6e586ce73116
-- title:
--   Quantum Channel: cp of kraus Rep
-- statement:
--   The Quantum Channel construction uses the cp of kraus Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L48-L58
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L48-L58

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

theorem QuantumChannel.cp_of_krausRep
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    KrausRep Φ κ → IsCompletelyPositive Φ := by sorry
