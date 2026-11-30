-- Prove2me | Theorems.hex_6d.hex_cf.Thm_GlobalTheory_Morita_MatrixUnits_map_partEquiv_comap
-- name    : GlobalTheory.Morita.MatrixUnits.map_partEquiv_comap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:01:58.637605+00:00
-- url     : https://prove2.me/theorems/6dcf8f61-e32e-408a-b8be-b7cb7d165a83
-- title:
--   Matrix Units: map part Equiv comap
-- statement:
--   The Matrix Units construction uses the map part Equiv comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L264-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L264-L279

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

theorem GlobalTheory.Morita.MatrixUnits.map_partEquiv_comap {L L' : Submodule R N} (hL : U.IsStable L) (hL' : U.IsStable L') (a : ι) :
    (L'.comap L.subtype).map (U.partEquiv hL a).toLinearMap =
      Submodule.pi Set.univ fun _ => (U.cornerPart a L').comap (U.cornerPart a L).subtype := by sorry
