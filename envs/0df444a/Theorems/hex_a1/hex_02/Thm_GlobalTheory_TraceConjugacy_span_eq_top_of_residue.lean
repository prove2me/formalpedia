-- Prove2me | Theorems.hex_a1.hex_02.Thm_GlobalTheory_TraceConjugacy_span_eq_top_of_residue
-- name    : GlobalTheory.TraceConjugacy.span_eq_top_of_residue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:05:30.450131+00:00
-- url     : https://prove2.me/theorems/a102ad8b-3d02-5aba-97e4-eaec7664defa
-- title:
--   Trace Conjugacy: span eq top of residue
-- statement:
--   The Trace Conjugacy construction uses the span eq top of residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjOfTraceEqResiduallyAbsIrreducibleDVR.lean#L80-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjOfTraceEqResiduallyAbsIrreducibleDVR.lean#L80-L91

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_5f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfSpanResidueEqTop
import Definitions.hex_78.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjOfTraceEqResiduallyAbsIrreducibleDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TraceConjugacy
open Matrix

theorem GlobalTheory.TraceConjugacy.span_eq_top_of_residue {O ι : Type} [CommRing O] [IsLocalRing O] {a : ℕ}
    (M : ι → Matrix (Fin a) (Fin a) O)
    (h : Submodule.span (IsLocalRing.ResidueField O)
      (Set.range fun g => (M g).map (IsLocalRing.residue O)) = ⊤) :
    Submodule.span O (Set.range M) = ⊤ := by sorry
