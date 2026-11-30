-- Prove2me | Theorems.hex_75.hex_a2.Thm_GlobalTheory_EtaleCoker_surjective_of_trace_of_smul_mem_range
-- name    : GlobalTheory.EtaleCoker.surjective_of_trace_of_smul_mem_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:31:24.430611+00:00
-- url     : https://prove2.me/theorems/75a21a0d-db9c-4d62-9a67-adc7cdf98d2e
-- title:
--   Etale Coker: surjective of trace of smul mem range
-- statement:
--   The Etale Coker construction uses the surjective of trace of smul mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveOfTraceOfSmulMemRange.lean#L7-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveOfTraceOfSmulMemRange.lean#L7-L69

import Mathlib
import Definitions.hex_db.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrIsUnit
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfTraceOfSmulMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.EtaleCoker

theorem GlobalTheory.EtaleCoker.surjective_of_trace_of_smul_mem_range (S A B : Type) [CommRing S] [IsLocalRing S]
    [IsDomain S] [CommRing A] [Algebra S A] [Module.Free S A] [Module.Finite S A]
    [Algebra.Etale S A] [CommRing B] [Algebra S B] [Module.Free S B] [Module.Finite S B]
    [Algebra.Etale S B] (φ : A →ₐ[S] B) (hφ : Function.Injective φ) (s : S) (hs : s ≠ 0)
    (hcok : ∀ b : B, s • b ∈ φ.range)
    (htr : ∀ x : A, Algebra.trace S B (φ x) = Algebra.trace S A x) : Function.Surjective φ := by sorry
