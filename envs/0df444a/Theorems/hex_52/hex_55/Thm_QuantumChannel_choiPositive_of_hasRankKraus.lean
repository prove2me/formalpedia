-- Prove2me | Theorems.hex_52.hex_55.Thm_QuantumChannel_choiPositive_of_hasRankKraus
-- name    : QuantumChannel.choiPositive_of_hasRankKraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:42:11.198965+00:00
-- url     : https://prove2.me/theorems/5255cbd8-2304-551b-beb5-cb23ed3d761d
-- title:
--   Quantum Channel: choi Positive of has Rank Kraus
-- statement:
--   The Quantum Channel construction uses the choi Positive of has Rank Kraus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L296-L300
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L296-L300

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

theorem QuantumChannel.choiPositive_of_hasRankKraus
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    HasRankKraus b Φ → ChoiPositive b Φ := by sorry
