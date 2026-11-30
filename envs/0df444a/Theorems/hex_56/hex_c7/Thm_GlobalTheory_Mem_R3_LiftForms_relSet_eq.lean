-- Prove2me | Theorems.hex_56.hex_c7.Thm_GlobalTheory_Mem_R3_LiftForms_relSet_eq
-- name    : GlobalTheory.Mem.R3.LiftForms.relSet_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:37.67585+00:00
-- url     : https://prove2.me/theorems/56c7ed81-5557-5fa6-a398-6608a88616ef
-- title:
--   Lift Forms: rel Set eq
-- statement:
--   The Lift Forms construction uses the rel Set eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanImageSpan.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanImageSpan.lean#L12-L18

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

theorem GlobalTheory.Mem.R3.LiftForms.relSet_eq {n : ℕ} (S : Set (Fin n → K)) :
    {x' : Fin n → K' | ∃ x ∈ S, ∀ (k k' : Fin n), (k : ℕ) = k' → x' k' = φ (x k)} = (fun x k => φ (x k)) '' S := by sorry
