-- Prove2me | Theorems.hex_5c.hex_b7.Thm_QuantumChannel_choi_iff_rank_kraus
-- name    : QuantumChannel.choi_iff_rank_kraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:47.562167+00:00
-- url     : https://prove2.me/theorems/5cb73fdc-b560-5c3c-a49f-cf97244ad1ca
-- title:
--   Quantum Channel: choi iff rank kraus
-- statement:
--   The Quantum Channel construction uses the choi iff rank kraus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L127-L130
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L127-L130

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

theorem QuantumChannel.choi_iff_rank_kraus
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    ChoiPositive b Φ ↔ HasRankKraus b Φ := by sorry
