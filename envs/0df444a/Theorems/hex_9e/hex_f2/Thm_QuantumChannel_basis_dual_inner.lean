-- Prove2me | Theorems.hex_9e.hex_f2.Thm_QuantumChannel_basis_dual_inner
-- name    : QuantumChannel.basis_dual_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:36:38.310748+00:00
-- url     : https://prove2.me/theorems/9ef21b23-9d74-52c1-b66a-a859e2e7bb32
-- title:
--   Quantum Channel: basis dual inner
-- statement:
--   The Quantum Channel construction uses the basis dual inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L314-L327
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Representations.lean#L314-L327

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

theorem QuantumChannel.basis_dual_inner
    {E : Type u} [Qudit E] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Module.Basis ι ℂ E) (i j : ι) :
    inner ℂ (b i)
      ((InnerProductSpace.toDual ℂ E).symm ((b.coord j).toContinuousLinearMap)) =
        if i = j then 1 else 0 := by sorry
