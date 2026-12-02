-- Prove2me | Theorems.hex_c4.hex_d7.Thm_QuantumChannel_choi_iff_kraus
-- name    : QuantumChannel.choi_iff_kraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:03.419881+00:00
-- url     : https://prove2.me/theorems/c4d7abdc-e2c4-5624-8bd2-dbeac12857b8
-- title:
--   Quantum Channel: choi iff kraus
-- statement:
--   Source: John Watrous, "The Theory of Quantum Information" (Cambridge University Press,
--   2018), Theorem 2.22. Partial correspondence to the equivalence between the Choi and Kraus
--   conditions. Generalized to an arbitrary algebraic basis, agreeing at the standard basis. The zero
--   map and zero dimensions are also allowed.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L150-L153
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L150-L153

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

theorem QuantumChannel.choi_iff_kraus
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    ChoiPositive b Φ ↔ HasKraus Φ := by sorry
