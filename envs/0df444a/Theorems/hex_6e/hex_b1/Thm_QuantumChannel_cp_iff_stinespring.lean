-- Prove2me | Theorems.hex_6e.hex_b1.Thm_QuantumChannel_cp_iff_stinespring
-- name    : QuantumChannel.cp_iff_stinespring
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:53.297163+00:00
-- url     : https://prove2.me/theorems/6eb139e8-4de9-5f5f-89cf-2dbd5cdbf348
-- title:
--   Quantum Channel: cp iff stinespring
-- statement:
--   Source: this paper, arXiv:2607.05492v1, formalization of the main results in §2 (no individual paper
--   theorem number is assigned).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L432-L436
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L432-L436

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

theorem QuantumChannel.cp_iff_stinespring
    (Φ : T ℋ₁ ℋ₂) :
    IsCompletelyPositive Φ ↔ HasStinespring Φ := by sorry
