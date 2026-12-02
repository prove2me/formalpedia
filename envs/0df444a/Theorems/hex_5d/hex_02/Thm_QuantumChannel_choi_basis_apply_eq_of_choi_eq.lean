-- Prove2me | Theorems.hex_5d.hex_02.Thm_QuantumChannel_choi_basis_apply_eq_of_choi_eq
-- name    : QuantumChannel.choi_basis_apply_eq_of_choi_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:12.47598+00:00
-- url     : https://prove2.me/theorems/5d025a12-df6e-5922-8fe5-28a6e2829102
-- title:
--   Quantum Channel: choi basis apply eq of choi eq
-- statement:
--   The Quantum Channel construction uses the choi basis apply eq of choi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L133-L170
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L133-L170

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

theorem QuantumChannel.choi_basis_apply_eq_of_choi_eq
    (b : Module.Basis ι ℂ ℋ₁) {Φ Ψ : T ℋ₁ ℋ₂}
    (h : choi b Φ = choi b Ψ) (i j : ι) :
    Φ (outer_product (b i) (b j)) = Ψ (outer_product (b i) (b j)) := by sorry
