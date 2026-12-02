-- Prove2me | Theorems.hex_83.hex_f5.Thm_QuantumChannel_dualTensorHomEquiv_symm_map
-- name    : QuantumChannel.dualTensorHomEquiv_symm_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:37:22.031191+00:00
-- url     : https://prove2.me/theorems/83f5c953-80aa-5c38-86e7-22ca1bb3d1e6
-- title:
--   Quantum Channel: dual Tensor Hom Equiv symm map
-- statement:
--   The Quantum Channel construction uses the dual Tensor Hom Equiv symm map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L229-L246
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L229-L246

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

theorem QuantumChannel.dualTensorHomEquiv_symm_map
    {R : Type*} [CommSemiring R]
    {M M' N N' : Type*}
    [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid N] [AddCommMonoid N']
    [Module R M] [Module R M'] [Module R N] [Module R N']
    [Module.Free R M] [Module.Finite R M]
    [Module.Free R M'] [Module.Finite R M']
    (f : M' →ₗ[R] M) (g : N →ₗ[R] N')
    (K : M →ₗ[R] N) :
    TensorProduct.map f.dualMap g ((dualTensorHomEquiv R M N).symm K)
      = (dualTensorHomEquiv R M' N').symm (g ∘ₗ K ∘ₗ f) := by sorry
