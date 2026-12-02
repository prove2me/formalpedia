-- Prove2me | Theorems.hex_9a.hex_b4.Thm_QuantumChannel_hasRankKraus_of_choiPositive
-- name    : QuantumChannel.hasRankKraus_of_choiPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:17.545166+00:00
-- url     : https://prove2.me/theorems/9ab4d2d8-6fbc-5918-882e-82e97eb9a0b8
-- title:
--   Quantum Channel: has Rank Kraus of choi Positive
-- statement:
--   Decompose the positive Choi operator into a rank-controlled sum of outer
--   products, then convert this decomposition to Kraus operators.
--   Source: this paper, arXiv:2607.05492v1, the implication from Choi positivity to a Kraus
--   representation with a rank condition in §2.B, p.12. The displayed theorem
--   (no separate number).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L115-L125
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L115-L125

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

theorem QuantumChannel.hasRankKraus_of_choiPositive
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    ChoiPositive b Φ → HasRankKraus b Φ := by sorry
