-- Prove2me | Theorems.hex_76.hex_b5.Thm_GlobalTheory_TraceAnnCompact_trace_traceDual_mul
-- name    : GlobalTheory.TraceAnnCompact.trace_traceDual_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:12:43.071439+00:00
-- url     : https://prove2.me/theorems/76b5374f-8c89-5fd9-9248-fa864a2b26ad
-- title:
--   Trace Ann Compact: trace trace Dual mul
-- statement:
--   The Trace Ann Compact construction uses the trace trace Dual mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceCharacterAnnihilatorCompact.lean#L57-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceCharacterAnnihilatorCompact.lean#L57-L68

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
open GlobalTheory GlobalTheory.TraceAnnCompact

theorem GlobalTheory.TraceAnnCompact.trace_traceDual_mul {F E ι : Type} [Field F] [Field E] [Algebra F E] [Module.Finite F E]
    [Algebra.IsSeparable F E] [Fintype ι] [DecidableEq ι] (R : Type) [CommRing R] [Algebra F R]
    (b : Module.Basis ι F E) (i : ι) (l : R ⊗[F] E) :
    Algebra.traceForm R (R ⊗[F] E) ((1 : R) ⊗ₜ[F] b.traceDual i) l =
      (Algebra.TensorProduct.basis R b).repr l i := by sorry
