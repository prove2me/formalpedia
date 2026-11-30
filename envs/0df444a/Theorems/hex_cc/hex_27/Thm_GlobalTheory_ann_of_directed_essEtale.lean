-- Prove2me | Theorems.hex_cc.hex_27.Thm_GlobalTheory_ann_of_directed_essEtale
-- name    : GlobalTheory.ann_of_directed_essEtale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:09:03.968215+00:00
-- url     : https://prove2.me/theorems/cc278dd9-714c-5466-8420-17c8f6db48af
-- title:
--   Global Theory: ann of directed ess Etale
-- statement:
--   The Global Theory construction uses the ann of directed ess Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnnihilatorOfDirectedEssentiallyEtaleUnion.lean#L8-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnnihilatorOfDirectedEssentiallyEtaleUnion.lean#L8-L45

import Mathlib
import Definitions.hex_8a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfEssentiallyEtaleLocalAlgebrasStatement
import Definitions.hex_2e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorOfDirectedEssentiallyEtaleUnion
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
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.ann_of_directed_essEtale : ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (Q : Ideal B) [Q.IsPrime] (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] (C : ι → Subalgebra R B), Monotone C → (∀ b : B, ∃ i, b ∈ C i) → (∀ i, (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Localization.AtPrime (Q.comap ((C i).val : C i →ₐ[R] B))))) → ∀ i, ∀ c ∈ C i, ∀ t : B, t ∉ Q → t * c = 0 → ∃ s ∈ C i, s ∉ Q ∧ s * c = 0 := by sorry
