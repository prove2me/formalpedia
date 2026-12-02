-- Prove2me | Theorems.hex_89.hex_d3.Thm_QuantumChannel_dualTensorHom_map
-- name    : QuantumChannel.dualTensorHom_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:37:19.896449+00:00
-- url     : https://prove2.me/theorems/89d3f43f-d2a7-5d47-9a6a-9bd067550015
-- title:
--   Quantum Channel: dual Tensor Hom map
-- statement:
--   The Quantum Channel construction uses the dual Tensor Hom map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L208-L227
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L208-L227

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.dualTensorHom_map
    {R : Type*} [CommSemiring R]
    {M M' N N' : Type*}
    [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid N] [AddCommMonoid N']
    [Module R M] [Module R M'] [Module R N] [Module R N']
    (f : M' →ₗ[R] M) (g : N →ₗ[R] N')
    (x : (Module.Dual R M) ⊗[R] N) :
    (dualTensorHom R M' N') (TensorProduct.map f.dualMap g x)
      = g ∘ₗ (dualTensorHom R M N x) ∘ₗ f := by sorry
