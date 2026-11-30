-- Prove2me | Theorems.hex_b2.hex_50.Thm_GlobalTheory_Morita_MatrixUnits_latIso_symm_apply
-- name    : GlobalTheory.Morita.MatrixUnits.latIso_symm_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:05:53.151836+00:00
-- url     : https://prove2.me/theorems/b2501fab-c687-4b4a-b05e-855d443d9a70
-- title:
--   Matrix Units: lat Iso symm apply
-- statement:
--   The Matrix Units construction uses the lat Iso symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L174-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean#L174-L174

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

theorem GlobalTheory.Morita.MatrixUnits.latIso_symm_apply (a : ι) (L₀ : Submodule R (U.corner a)) : ((U.latIso a).symm L₀).1 = U.spread a L₀ := by sorry
