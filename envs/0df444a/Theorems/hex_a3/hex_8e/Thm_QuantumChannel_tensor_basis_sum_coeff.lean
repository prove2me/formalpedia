-- Prove2me | Theorems.hex_a3.hex_8e.Thm_QuantumChannel_tensor_basis_sum_coeff
-- name    : QuantumChannel.tensor_basis_sum_coeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:59.178219+00:00
-- url     : https://prove2.me/theorems/a38e515b-fc66-545f-85a8-ea7395da41a8
-- title:
--   Quantum Channel: tensor basis sum coeff
-- statement:
--   The Quantum Channel construction uses the tensor basis sum coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L90-L131
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L90-L131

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

theorem QuantumChannel.tensor_basis_sum_coeff
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Module.Basis ι ℂ E) (p q : ι) (S : ι → ι → L F) :
    (TensorProduct.rid ℂ (L F) : (L F ⊗[ℂ] ℂ) →ₗ[ℂ] L F)
      ((TensorProduct.map LinearMap.id
        { toFun := fun X : L E =>
            b.coord q (X ((InnerProductSpace.toDual ℂ E).symm ((b.coord p).toContinuousLinearMap)))
          map_add' := by intro X Y; simp
          map_smul' := by intro c X; simp })
        (∑ i : ι, ∑ j : ι, S i j ⊗ₜ[ℂ] outer_product (b i) (b j))) =
      S p q := by sorry
