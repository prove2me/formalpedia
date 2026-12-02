-- Prove2me | Theorems.hex_6d.hex_74.Thm_QuantumChannel_dual_symm_comm
-- name    : QuantumChannel.dual_symm_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:37:25.299758+00:00
-- url     : https://prove2.me/theorems/6d742806-bb2c-5955-8708-f54e7463f1e6
-- title:
--   Quantum Channel: dual symm comm
-- statement:
--   The Quantum Channel construction uses the dual symm comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L268-L275
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L268-L275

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

theorem QuantumChannel.dual_symm_comm {R : Type*} [CommSemiring R]
    {M : Type*} [AddCommMonoid M] [Module R M] [Module.Free R M]
    (b : Module.Basis ι R M) (x y : Module.Dual R M) :
  x (b.toDualEquiv.symm y) = y (b.toDualEquiv.symm x) := by sorry
