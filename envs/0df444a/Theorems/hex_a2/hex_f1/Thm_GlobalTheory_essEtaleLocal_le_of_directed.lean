-- Prove2me | Theorems.hex_a2.hex_f1.Thm_GlobalTheory_essEtaleLocal_le_of_directed
-- name    : GlobalTheory.essEtaleLocal_le_of_directed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:56.244876+00:00
-- url     : https://prove2.me/theorems/a2f1f06f-f593-42ff-ac3d-86d30240e05c
-- title:
--   Global Theory: ess Etale Local le of directed
-- statement:
--   The Global Theory construction uses the ess Etale Local le of directed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EssEtaleLocalLeOfDirected.lean#L7-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EssEtaleLocalLeOfDirected.lean#L7-L52

import Mathlib
import Definitions.hex_0a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssEtaleLocalLeOfDirected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.essEtaleLocal_le_of_directed :
  ∀ (R T : Type) [CommRing R] [CommRing T] [Algebra R T] (U : Subalgebra R T) (μ : Type) [Preorder μ] [IsDirected μ (· ≤ ·)] [Nonempty μ] (V : μ → Subalgebra R T), Monotone V → (∀ x ∈ U, ∃ m, x ∈ V m) → (∀ m, ∀ x ∈ V m, ∀ y ∈ U, x * y = 1 → ∃ z ∈ V m, x * z = 1) → ∀ (W : Subalgebra R T), W ≤ U → (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] W)) → ∃ m, W ≤ V m := by sorry
