-- Prove2me | Theorems.hex_7e.hex_e4.Thm_QuantumChannel_cp_iff_kraus
-- name    : QuantumChannel.cp_iff_kraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:48.341049+00:00
-- url     : https://prove2.me/theorems/7ee49fc6-aebb-5d78-b666-7b432e7ca21d
-- title:
--   Quantum Channel: cp iff kraus
-- statement:
--   Source: this paper, arXiv:2607.05492v1, formalization of the main results in §2 (no individual paper
--   theorem number is assigned).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L411-L415
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L411-L415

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

theorem QuantumChannel.cp_iff_kraus
    (Φ : T ℋ₁ ℋ₂) :
    IsCompletelyPositive Φ ↔ HasKraus Φ := by sorry
