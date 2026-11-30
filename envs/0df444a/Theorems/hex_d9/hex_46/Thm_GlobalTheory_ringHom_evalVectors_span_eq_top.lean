-- Prove2me | Theorems.hex_d9.hex_46.Thm_GlobalTheory_ringHom_evalVectors_span_eq_top
-- name    : GlobalTheory.ringHom_evalVectors_span_eq_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:10:06.245197+00:00
-- url     : https://prove2.me/theorems/d946d48a-67b7-42c2-8138-70d06562468e
-- title:
--   Global Theory: ring Hom eval Vectors span eq top
-- statement:
--   The Global Theory construction uses the ring Hom eval Vectors span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpeiserDescentSpan.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpeiserDescentSpan.lean#L7-L41

import Mathlib
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpeiserDescentSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Finset

theorem GlobalTheory.ringHom_evalVectors_span_eq_top {L Ω : Type} [Field L] [Field Ω]
    (S : Set (L →+* Ω)) [Fintype S] :
    Submodule.span Ω (Set.range fun c : L => fun h : S => (h : L →+* Ω) c) = ⊤ := by sorry
