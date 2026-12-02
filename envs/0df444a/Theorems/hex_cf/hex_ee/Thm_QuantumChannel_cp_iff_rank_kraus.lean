-- Prove2me | Theorems.hex_cf.hex_ee.Thm_QuantumChannel_cp_iff_rank_kraus
-- name    : QuantumChannel.cp_iff_rank_kraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:51.492657+00:00
-- url     : https://prove2.me/theorems/cfee0679-f0f5-5e28-ba67-c9621256d450
-- title:
--   Quantum Channel: cp iff rank kraus
-- statement:
--   Source: this paper, arXiv:2607.05492v1, formalization of the main results in §2 (no individual paper
--   theorem number is assigned).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L421-L426
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L421-L426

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

theorem QuantumChannel.cp_iff_rank_kraus
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    (b : Module.Basis κ ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    IsCompletelyPositive Φ ↔ HasRankKraus b Φ := by sorry
