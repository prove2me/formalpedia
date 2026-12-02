-- Prove2me | Theorems.hex_6c.hex_c9.Thm_QuantumChannel_vec_apply
-- name    : QuantumChannel.vec_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:09.438789+00:00
-- url     : https://prove2.me/theorems/6cc9c153-9ec0-5f28-9281-1de46c31ae04
-- title:
--   Quantum Channel: vec apply
-- statement:
--   Source: John Watrous, "The Theory of Quantum Information" (Cambridge University Press, 2018), Eq.
--   (1.127). Generalization to an arbitrary finite algebraic basis. Partial correspondence that agrees
--   upon specialization to the standard basis of the source.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L329-L350
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L329-L350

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

theorem QuantumChannel.vec_apply (b : Module.Basis ι ℂ ℋ₂)
  (C : ℋ₂ →ₗ[ℂ] ℋ₁) :
  vec b C = ∑ i : ι, (C (b i)) ⊗ₜ[ℂ] (b i) := by sorry
