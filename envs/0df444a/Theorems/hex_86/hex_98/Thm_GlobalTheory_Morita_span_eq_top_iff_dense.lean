-- Prove2me | Theorems.hex_86.hex_98.Thm_GlobalTheory_Morita_span_eq_top_iff_dense
-- name    : GlobalTheory.Morita.span_eq_top_iff_dense
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:57:51.208796+00:00
-- url     : https://prove2.me/theorems/8698a1a7-34af-484b-8792-ecce57a8dc1d
-- title:
--   Morita: span eq top iff dense
-- statement:
--   The Morita construction uses the span eq top iff dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L398-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L398-L434

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]

theorem GlobalTheory.Morita.span_eq_top_iff_dense (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Module K N]
    [IsScalarTower R K N] (L : Submodule R N) :
    Submodule.span K (L : Set N) = ⊤ ↔ ∀ x : N, ∃ r ∈ nonZeroDivisors R, r • x ∈ L := by sorry
