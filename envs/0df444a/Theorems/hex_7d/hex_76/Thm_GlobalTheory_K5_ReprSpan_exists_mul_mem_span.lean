-- Prove2me | Theorems.hex_7d.hex_76.Thm_GlobalTheory_K5_ReprSpan_exists_mul_mem_span
-- name    : GlobalTheory.K5.ReprSpan.exists_mul_mem_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:00:31.170711+00:00
-- url     : https://prove2.me/theorems/7d76a553-197f-42b8-a495-3b4fb2ca0862
-- title:
--   Repr Span: exists mul mem span
-- statement:
--   The Repr Span construction uses the exists mul mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMulMemSpanAlgebraicOverPadicIntegers.lean#L38-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMulMemSpanAlgebraicOverPadicIntegers.lean#L38-L94

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_4f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulMemSpanAlgebraicOverPadicIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.ReprSpan
open Polynomial
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.ReprSpan.exists_mul_mem_span : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ b ∈ Subfield.closure (Set.range (algebraMap (O0 p) Ω) ∪ {x | IsAlgZp p x}),
    ∃ g : O0 p, g ≠ 0 ∧ algebraMap (O0 p) Ω g * b ∈ Submodule.span (O0 p) {x : Ω | IsAlgZp p x} := by sorry
