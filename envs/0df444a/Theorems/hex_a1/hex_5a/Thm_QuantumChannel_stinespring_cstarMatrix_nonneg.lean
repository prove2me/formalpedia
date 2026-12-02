-- Prove2me | Theorems.hex_a1.hex_5a.Thm_QuantumChannel_stinespring_cstarMatrix_nonneg
-- name    : QuantumChannel.stinespring_cstarMatrix_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:42:45.015935+00:00
-- url     : https://prove2.me/theorems/a15aaa0d-ebec-58e4-857d-a1810c539728
-- title:
--   Quantum Channel: stinespring cstar Matrix nonneg
-- statement:
--   The Quantum Channel construction uses the stinespring cstar Matrix nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L58-L76
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L58-L76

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

theorem QuantumChannel.stinespring_cstarMatrix_nonneg
    {ℋ₃ : Type u} [Qudit ℋ₃]
    (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) (hΦ : StinespringRep Φ ℋ₃) :
    ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (L ℋ₁)),
      0 ≤ M → 0 ≤ M.map Φ := by sorry
