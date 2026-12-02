-- Prove2me | Theorems.hex_4d.hex_39.Thm_QuantumChannel_isPositiveMap_traceOutRightKraus
-- name    : QuantumChannel.isPositiveMap_traceOutRightKraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:12.874041+00:00
-- url     : https://prove2.me/theorems/4d39d736-e284-5e4e-8d26-28a0173095be
-- title:
--   Quantum Channel: is Positive Map trace Out Right Kraus
-- statement:
--   The Quantum Channel construction uses the is Positive Map trace Out Right Kraus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L208-L217
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L208-L217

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

theorem QuantumChannel.isPositiveMap_traceOutRightKraus
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂)) :
    IsPositiveMap (krausSuperoperator A) := by sorry
