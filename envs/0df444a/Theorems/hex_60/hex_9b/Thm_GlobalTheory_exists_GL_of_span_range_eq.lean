-- Prove2me | Theorems.hex_60.hex_9b.Thm_GlobalTheory_exists_GL_of_span_range_eq
-- name    : GlobalTheory.exists_GL_of_span_range_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:29:32.829207+00:00
-- url     : https://prove2.me/theorems/609b75e8-b288-44c2-b913-b3ba403ade77
-- title:
--   Global Theory: exists GL of span range eq
-- statement:
--   The Global Theory construction uses the exists GL of span range eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGLOfSpanRangeEqLocalRing.lean#L52-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGLOfSpanRangeEqLocalRing.lean#L52-L93

import Mathlib
import Definitions.hex_4a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGLOfSpanRangeEqLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators Matrix
open GlobalTheory

theorem GlobalTheory.exists_GL_of_span_range_eq : ∀ (O M : Type) [CommRing O] [IsLocalRing O] [AddCommGroup M]
    [Module O M] (n : ℕ) (x y : Fin n → M),
    Submodule.span O (Set.range x) = Submodule.span O (Set.range y) →
    ∃ h : GL (Fin n) O, ∀ i, y i = ∑ j, (h : Matrix (Fin n) (Fin n) O) i j • x j := by sorry
