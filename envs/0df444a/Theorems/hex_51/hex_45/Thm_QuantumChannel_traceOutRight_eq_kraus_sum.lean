-- Prove2me | Theorems.hex_51.hex_45.Thm_QuantumChannel_traceOutRight_eq_kraus_sum
-- name    : QuantumChannel.traceOutRight_eq_kraus_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:42:43.452525+00:00
-- url     : https://prove2.me/theorems/514565fa-e6df-539c-a4b3-4b64f48fc10c
-- title:
--   Quantum Channel: trace Out Right eq kraus sum
-- statement:
--   The Quantum Channel construction uses the trace Out Right eq kraus sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L474-L490
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L474-L490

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

theorem QuantumChannel.traceOutRight_eq_kraus_sum
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (b : OrthonormalBasis κ ℂ F) (X : L (E ⊗[ℂ] F)) :
    traceOutRight (ℋ₂ := E) (ℋ₃ := F) X =
      (∑ i : κ,
        (tensorRightSlice (E := E) (F := F) b i).comp
          (X.comp (LinearMap.adjoint (tensorRightSlice (E := E) (F := F) b i))) : L E) := by sorry
