-- Prove2me | Theorems.hex_4b.hex_65.Thm_QuantumChannel_basis_sum_dual
-- name    : QuantumChannel.basis_sum_dual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:39.636184+00:00
-- url     : https://prove2.me/theorems/4b65350e-57ee-5e4f-8969-9864893748c9
-- title:
--   Quantum Channel: basis sum dual
-- statement:
--   The Quantum Channel construction uses the basis sum dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L329-L338
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L329-L338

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

theorem QuantumChannel.basis_sum_dual
    {E : Type u} [Qudit E] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Module.Basis ι ℂ E) (x : E) :
    x =
      ∑ i : ι, inner ℂ (b i) x •
        ((InnerProductSpace.toDual ℂ E).symm ((b.coord i).toContinuousLinearMap)) := by sorry
