-- Prove2me | Theorems.hex_7e.hex_a9.Thm_QuantumChannel_finrank_kraus_environment
-- name    : QuantumChannel.finrank_kraus_environment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:33.638159+00:00
-- url     : https://prove2.me/theorems/7ea9acad-c287-53ea-960c-e3c63b3806f6
-- title:
--   Quantum Channel: finrank kraus environment
-- statement:
--   The Quantum Channel construction uses the finrank kraus environment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L297-L300
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L297-L300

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

theorem QuantumChannel.finrank_kraus_environment
    {κ : Type u} [DecidableEq κ] [Fintype κ] :
    Module.finrank ℂ (EuclideanSpace ℂ κ) = Fintype.card κ := by sorry
