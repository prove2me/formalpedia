-- Prove2me | Theorems.hex_49.hex_29.Thm_QuantumChannel_hasKraus_of_amplificationPositive
-- name    : QuantumChannel.hasKraus_of_amplificationPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:17.802413+00:00
-- url     : https://prove2.me/theorems/4929e41c-febc-5e7e-b351-ffb75d2217eb
-- title:
--   Quantum Channel: has Kraus of amplification Positive
-- statement:
--   The Quantum Channel construction uses the has Kraus of amplification Positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L285-L291
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L285-L291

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

theorem QuantumChannel.hasKraus_of_amplificationPositive
    (Φ : T ℋ₁ ℋ₂) :
    AmplificationPositive Φ → HasKraus Φ := by sorry
