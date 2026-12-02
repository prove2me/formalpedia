-- Prove2me | Theorems.hex_62.hex_9f.Thm_QuantumChannel_inner_vec_eq_trace
-- name    : QuantumChannel.inner_vec_eq_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:37:37.34729+00:00
-- url     : https://prove2.me/theorems/629ffb67-9a65-5e1a-ae31-07345d55bc85
-- title:
--   Quantum Channel: inner vec eq trace
-- statement:
--   Source: this paper, arXiv:2607.05492v1, the identity between the vectorization inner product and the
--   trace in §2.B, p.10. The displayed lemma
--   `inner_vec_eq_trace` (no separate number).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L357-L376
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L357-L376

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

theorem QuantumChannel.inner_vec_eq_trace
  (b : OrthonormalBasis ι ℂ ℋ₂)
  (A B : ℋ₂ →ₗ[ℂ] ℋ₁) :
  inner ℂ (vec b.toBasis A) (vec b.toBasis B) = Tr (A† ∘ₗ B) := by sorry
