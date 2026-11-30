-- Prove2me | Theorems.hex_70.hex_25.Thm_GlobalTheory_T_annihilator_of_directed_essentiallyEtale_union
-- name    : GlobalTheory.T.annihilator_of_directed_essentiallyEtale_union
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:22:12.081901+00:00
-- url     : https://prove2.me/theorems/7025d444-54e2-5c3f-b65d-37e50fa54267
-- title:
--   T: annihilator of directed essentially Etale union
-- statement:
--   The T construction uses the annihilator of directed essentially Etale union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnnihilatorOfDirectedEssentiallyEtaleUnionStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnnihilatorOfDirectedEssentiallyEtaleUnionStatement.lean#L5-L6

import Mathlib
import Definitions.hex_2e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorOfDirectedEssentiallyEtaleUnion
import Definitions.hex_39.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorOfDirectedEssentiallyEtaleUnionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.annihilator_of_directed_essentiallyEtale_union : ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (Q : Ideal B) [Q.IsPrime] (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] (C : ι → Subalgebra R B), Monotone C → (∀ b : B, ∃ i, b ∈ C i) → (∀ i, (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Localization.AtPrime (Q.comap ((C i).val : C i →ₐ[R] B))))) → ∀ i, ∀ c ∈ C i, ∀ t : B, t ∉ Q → t * c = 0 → ∃ s ∈ C i, s ∉ Q ∧ s * c = 0 := by sorry
