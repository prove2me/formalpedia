-- Prove2me | Theorems.hex_4b.hex_fa.Thm_GlobalTheory_span_inf_eq_of_span_eq_top
-- name    : GlobalTheory.span_inf_eq_of_span_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:41:31.852161+00:00
-- url     : https://prove2.me/theorems/4bfa24ed-4468-4e7a-9abe-4a07f05998f0
-- title:
--   Global Theory: span inf eq of span eq top
-- statement:
--   The Global Theory construction uses the span inf eq of span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpanIntersectionSubspace.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpanIntersectionSubspace.lean#L18-L40

import Mathlib
import Definitions.hex_d0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreMore
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanIntersectionSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.span_inf_eq_of_span_eq_top (K : Type) [Field K] [NumberField K] (r : ℕ)
    (E : Submodule (𝓞 K) (Fin r → K)) (V : Submodule K (Fin r → K))
    (hE : Submodule.span K (E : Set (Fin r → K)) = ⊤) :
    Submodule.span K ((E ⊓ V.restrictScalars (𝓞 K) : Submodule (𝓞 K) (Fin r → K)) :
      Set (Fin r → K)) = V := by sorry
