-- Prove2me | Theorems.hex_54.hex_fc.Thm_GlobalTheory_Morita_MatrixUnits_map_toPi
-- name    : GlobalTheory.Morita.MatrixUnits.map_toPi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:01:23.132409+00:00
-- url     : https://prove2.me/theorems/54fc65dc-dec3-44e8-8307-bde57faf7e56
-- title:
--   Matrix Units: map to Pi
-- statement:
--   The Matrix Units construction uses the map to Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L176-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L176-L179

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

theorem GlobalTheory.Morita.MatrixUnits.map_toPi {L : Submodule R N} (hL : U.IsStable L) (a : ι) :
    L.map (U.toPi a).toLinearMap = Submodule.pi Set.univ fun _ => U.cornerPart a L := by sorry
