-- Prove2me | Theorems.hex_bd.hex_8e.Thm_QuantumChannel_card_nonzero_eigenvalues_eq_finrank_range
-- name    : QuantumChannel.card_nonzero_eigenvalues_eq_finrank_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:37:41.813001+00:00
-- url     : https://prove2.me/theorems/bd8e631e-759a-5b91-96f6-102b2545a494
-- title:
--   Quantum Channel: card nonzero eigenvalues eq finrank range
-- statement:
--   The Quantum Channel construction uses the card nonzero eigenvalues eq finrank range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L54-L80
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L54-L80

import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]

theorem QuantumChannel.card_nonzero_eigenvalues_eq_finrank_range
    {E : Type u} [Qudit E] (T : L E) (hT : 0 ≤ T) :
    let n := Module.finrank ℂ E
    let hSym : T.IsSymmetric := (LinearMap.nonneg_iff_isPositive T).mp hT |>.isSymmetric
    Fintype.card { i : Fin n // hSym.eigenvalues rfl i ≠ 0 } =
      Module.finrank ℂ (LinearMap.range T) := by sorry
