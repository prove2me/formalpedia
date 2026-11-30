-- Prove2me | Theorems.hex_97.hex_00.Thm_GlobalTheory_Morita_MatrixUnits_fg_iff
-- name    : GlobalTheory.Morita.MatrixUnits.fg_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:56:33.453422+00:00
-- url     : https://prove2.me/theorems/9700ede0-8fe6-4268-9e40-3ae87ce5248a
-- title:
--   Matrix Units: fg iff
-- statement:
--   The Matrix Units construction uses the fg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L294-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L294-L303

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

theorem GlobalTheory.Morita.MatrixUnits.fg_iff {L : Submodule R N} (hL : U.IsStable L) (a : ι) :
    L.FG ↔ (U.cornerPart a L).FG := by sorry
