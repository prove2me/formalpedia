-- Prove2me | Theorems.hex_a8.hex_d9.Thm_GlobalTheory_Mem_R3_LiftForms_span_image_span
-- name    : GlobalTheory.Mem.R3.LiftForms.span_image_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:37.37812+00:00
-- url     : https://prove2.me/theorems/a8d91f5b-4565-5cba-87e8-7e361a0fc8d7
-- title:
--   Lift Forms: span image span
-- statement:
--   The Lift Forms construction uses the span image span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanImageSpan.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanImageSpan.lean#L20-L41

import Mathlib
import Definitions.hex_24.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemPrimeOf
import Definitions.hex_15.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanImageSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftForms
variable {K K' : Type} [Field K] [Field K'] [NumberField K] [NumberField K'] (φ : K →+* K')

theorem GlobalTheory.Mem.R3.LiftForms.span_image_span {n : ℕ} (S : Set (Fin n → K)) :
    Submodule.span (𝓞 K') ((fun x k => φ (x k)) '' (Submodule.span (𝓞 K) S : Set (Fin n → K))) =
      Submodule.span (𝓞 K') ((fun (x : Fin n → K) k => φ (x k)) '' S) := by sorry
