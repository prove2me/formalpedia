-- Prove2me | Theorems.hex_93.hex_16.Thm_GlobalTheory_ConjugateIntersectionMembership_mem_inter_conj_iff
-- name    : GlobalTheory.ConjugateIntersectionMembership.mem_inter_conj_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:20:44.63687+00:00
-- url     : https://prove2.me/theorems/9316dc45-944c-5353-bdb7-835b9c4f1ec5
-- title:
--   Conjugate Intersection Membership: mem inter conj iff
-- statement:
--   The Conjugate Intersection Membership construction uses the mem inter conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemInterConjIff.lean#L5-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemInterConjIff.lean#L5-L11

import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_1a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemInterConjIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjugateIntersectionMembership

theorem GlobalTheory.ConjugateIntersectionMembership.mem_inter_conj_iff {H : Type} [Group H] {T L : Subgroup H} {x g : H} :
    g ∈ GlobalTheory.LKLoc.locPart T L x ↔ g ∈ T ∧ x⁻¹ * g * x ∈ L := by sorry
