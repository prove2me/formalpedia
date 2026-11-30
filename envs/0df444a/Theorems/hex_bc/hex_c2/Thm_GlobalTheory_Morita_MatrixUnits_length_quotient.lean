-- Prove2me | Theorems.hex_bc.hex_c2.Thm_GlobalTheory_Morita_MatrixUnits_length_quotient
-- name    : GlobalTheory.Morita.MatrixUnits.length_quotient
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:01:19.83163+00:00
-- url     : https://prove2.me/theorems/bcc2e2ff-cea4-5de4-9388-ececd562478b
-- title:
--   Matrix Units: length quotient
-- statement:
--   The Matrix Units construction uses the length quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L281-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L281-L286

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)

theorem GlobalTheory.Morita.MatrixUnits.length_quotient {L L' : Submodule R N} (hL : U.IsStable L) (hL' : U.IsStable L') (a : ι) :
    Module.length R (L ⧸ L'.comap L.subtype) =
      Fintype.card ι * Module.length R (U.cornerPart a L ⧸ (U.cornerPart a L').comap (U.cornerPart a L).subtype) := by sorry
