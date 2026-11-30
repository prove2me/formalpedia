-- Prove2me | Theorems.hex_b9.hex_6b.Thm_GlobalTheory_fibre_going_down_tensor
-- name    : GlobalTheory.fibre_going_down_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T22:46:24.317435+00:00
-- url     : https://prove2.me/theorems/b96bc78e-6113-4ae1-b6dc-0aa7ca884483
-- title:
--   Global Theory: fibre going down tensor
-- statement:
--   The Global Theory construction uses the fibre going down tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreGoingDownTensor.lean#L6-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreGoingDownTensor.lean#L6-L102

import Mathlib
import Definitions.hex_5a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreGoingDownTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory

theorem GlobalTheory.fibre_going_down_tensor : ∀ (S A C : Type) [CommRing S] [CommRing A] [CommRing C] [Algebra S A] [Algebra S C]
    (u : Ideal (TensorProduct S A C)) [u.IsPrime] (Q₁ : Ideal C) [Q₁.IsPrime],
    Q₁ ≤ u.comap (Algebra.TensorProduct.includeRight : C →ₐ[S] TensorProduct S A C) →
    Q₁.comap (algebraMap S C) = u.comap (algebraMap S (TensorProduct S A C)) →
    ∃ Q : Ideal (TensorProduct S A C), Q.IsPrime ∧ Q ≤ u ∧
      Q.comap (Algebra.TensorProduct.includeRight : C →ₐ[S] TensorProduct S A C) = Q₁ ∧
      Q.comap (algebraMap A (TensorProduct S A C)) = u.comap (algebraMap A (TensorProduct S A C)) := by sorry
