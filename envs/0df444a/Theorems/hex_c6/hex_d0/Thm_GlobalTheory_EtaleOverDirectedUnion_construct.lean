-- Prove2me | Theorems.hex_c6.hex_d0.Thm_GlobalTheory_EtaleOverDirectedUnion_construct
-- name    : GlobalTheory.EtaleOverDirectedUnion.construct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:31:09.614799+00:00
-- url     : https://prove2.me/theorems/c6d052d9-d281-47a0-9a9d-c94c8bdfaccf
-- title:
--   Etale Over Directed Union: construct
-- statement:
--   The Etale Over Directed Union construction uses the construct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOverDirectedUnionEssEtaleLocal.lean#L46-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOverDirectedUnionEssEtaleLocal.lean#L46-L79

import Mathlib
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalRingOfLocalizationStatement
import Definitions.hex_dd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinBaseChangeImageStatement
import Definitions.hex_89.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOverDirectedUnionEssEtaleLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.EtaleOverDirectedUnion

theorem GlobalTheory.EtaleOverDirectedUnion.construct : ∀ (R S B : Type) [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra S B] [Algebra R B] [IsScalarTower R S B] [Algebra.Etale S B], (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι) (Si : ι → Subalgebra R S), Monotone Si ∧ (∀ s : S, ∃ i, s ∈ Si i) ∧ ∀ i, (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Si i))) → ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι) (C : ι → Subalgebra R B), Monotone C ∧ (∀ b : B, ∃ i, b ∈ C i) ∧ ∀ i (P : Ideal (C i)) (_ : P.IsPrime), (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Localization.AtPrime P)) := by sorry
