-- Prove2me | Theorems.hex_c6.hex_ec.Thm_QuantumChannel_amplificationPositive_of_cp
-- name    : QuantumChannel.amplificationPositive_of_cp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:17.501479+00:00
-- url     : https://prove2.me/theorems/c6ec434d-b145-5716-b495-6e1fd22d5c94
-- title:
--   Quantum Channel: amplification Positive of cp
-- statement:
--   Complete positivity implies positivity of the amplification by `cp_amplify`.
--   Source: this paper, arXiv:2607.05492v1, the implication from complete positivity to positivity of
--   the amplification in §2.B, p.12. The displayed theorem
--   (no separate number).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L103-L106
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L103-L106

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

theorem QuantumChannel.amplificationPositive_of_cp
    (Φ : T ℋ₁ ℋ₂) :
    IsCompletelyPositive Φ → AmplificationPositive Φ := by sorry
