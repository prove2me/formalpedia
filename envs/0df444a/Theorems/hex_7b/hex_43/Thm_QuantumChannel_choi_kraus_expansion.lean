-- Prove2me | Theorems.hex_7b.hex_43.Thm_QuantumChannel_choi_kraus_expansion
-- name    : QuantumChannel.choi_kraus_expansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:52.525189+00:00
-- url     : https://prove2.me/theorems/7b439c84-1e89-55d0-9e9f-87efa6be7b25
-- title:
--   Quantum Channel: choi kraus expansion
-- statement:
--   The Quantum Channel construction uses the choi kraus expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L204-L235
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L204-L235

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

theorem QuantumChannel.choi_kraus_expansion
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (b : Module.Basis ι ℂ ℋ₁) (A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂)) :
    choi b (∑ a : κ, krausTerm (A a)) =
      ∑ a : κ, outer_product (vec b (A a)) (vec b (A a)) := by sorry
