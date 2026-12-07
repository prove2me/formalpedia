-- Prove2me | Theorems.hex_78.hex_cb.Thm_GlobalTheory_mem_span_equivariant_into_of_mem_imgSpan
-- name    : GlobalTheory.mem_span_equivariant_into_of_mem_imgSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:30:59.924361+00:00
-- url     : https://prove2.me/theorems/78cbef05-abaa-5855-a310-c3050f0ed130
-- title:
--   Global Theory: mem span equivariant into of mem img Span
-- statement:
--   The Global Theory construction uses the mem span equivariant into of mem img Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantSubmoduleInImageSpan.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantSubmoduleInImageSpan.lean#L9-L44

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_b9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMemSpanRangeLeOfIsSimpleModule
import Definitions.hex_a2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSubmoduleInImageSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Representation

theorem GlobalTheory.mem_span_equivariant_into_of_mem_imgSpan :
    ∀ (G U W : Type) [Group G] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G U) (ρ : Representation ℂ G W), π.IsIrreducible →
    ∀ M : Submodule ℂ W, (∀ g, ∀ w ∈ M, ρ g w ∈ M) → ∀ w ∈ M, w ∈ GlobalTheory.LocTypeGood.imgSpan π ρ →
      w ∈ Submodule.span ℂ {y | ∃ T : U →ₗ[ℂ] W, (∀ g, T ∘ₗ π g = ρ g ∘ₗ T) ∧ (∀ u, T u ∈ M) ∧ ∃ u, y = T u} := by sorry
