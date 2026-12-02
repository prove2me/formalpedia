-- Prove2me | Theorems.hex_be.hex_53.Thm_QuantumChannel_hasKraus_of_choiPositive
-- name    : QuantumChannel.hasKraus_of_choiPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:19.372841+00:00
-- url     : https://prove2.me/theorems/be530ea7-b0d0-5db8-b38b-f1e575537f0e
-- title:
--   Quantum Channel: has Kraus of choi Positive
-- statement:
--   The Quantum Channel construction uses the has Kraus of choi Positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L138-L142
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L138-L142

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

theorem QuantumChannel.hasKraus_of_choiPositive
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    ChoiPositive b Φ → HasKraus Φ := by sorry
