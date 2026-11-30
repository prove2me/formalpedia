-- Prove2me | Theorems.hex_8b.hex_80.Thm_GlobalTheory_SemisimpleTraceForm_semisimple_span
-- name    : GlobalTheory.SemisimpleTraceForm.semisimple_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:50:08.817346+00:00
-- url     : https://prove2.me/theorems/8b803466-92b1-5c49-9bff-21d68f9249cb
-- title:
--   Semisimple Trace Form: semisimple span
-- statement:
--   The Semisimple Trace Form construction uses the semisimple span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceFormNondegenerate.lean#L25-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceFormNondegenerate.lean#L25-L77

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

theorem GlobalTheory.SemisimpleTraceForm.semisimple_span {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
    (ρ : Γ →* GL (Fin n) k) (h : IsSSRep ρ) : IsSemisimpleRing (spanAlg ρ) := by sorry
