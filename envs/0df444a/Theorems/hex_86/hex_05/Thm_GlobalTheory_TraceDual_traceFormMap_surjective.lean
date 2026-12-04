-- Prove2me | Theorems.hex_86.hex_05.Thm_GlobalTheory_TraceDual_traceFormMap_surjective
-- name    : GlobalTheory.TraceDual.traceFormMap_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:39:16.377923+00:00
-- url     : https://prove2.me/theorems/860534c7-296f-540e-81e8-2d3516835648
-- title:
--   Trace Dual: trace Form Map surjective
-- statement:
--   The Trace Dual construction uses the trace Form Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormMapSurjective.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormMapSurjective.lean#L45-L49

import Mathlib
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_a2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormMapSurjective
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
open GlobalTheory GlobalTheory.TraceDual

theorem GlobalTheory.TraceDual.traceFormMap_surjective (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] :
    Function.Surjective (traceFormMap F κ) := by sorry
