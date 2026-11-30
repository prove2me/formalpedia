-- Prove2me | Theorems.hex_8a.hex_ec.Thm_GlobalTheory_SemisimpleTraceForm_trace_form_nondegenerate
-- name    : GlobalTheory.SemisimpleTraceForm.trace_form_nondegenerate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:50:08.401194+00:00
-- url     : https://prove2.me/theorems/8aeca995-7706-54d9-9d9d-ed8cf1706df5
-- title:
--   Semisimple Trace Form: trace form nondegenerate
-- statement:
--   The Semisimple Trace Form construction uses the trace form nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceFormNondegenerate.lean#L79-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceFormNondegenerate.lean#L79-L116

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_21.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniNilp
import Definitions.hex_9e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerate
import Definitions.hex_51.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceFormNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.TraceSemisimple
open GlobalTheory GlobalTheory.SemisimpleTraceForm

theorem GlobalTheory.SemisimpleTraceForm.trace_form_nondegenerate :
    ∀ {Γ k : Type} [Group Γ] [Field k] [CharZero k] {n : ℕ} (ρ : Γ →* GL (Fin n) k),
      IsSSRep ρ → ∀ x ∈ spanAlg ρ,
        (∀ g : Γ, Matrix.trace (x * ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) = 0) →
        x = 0 := by sorry
