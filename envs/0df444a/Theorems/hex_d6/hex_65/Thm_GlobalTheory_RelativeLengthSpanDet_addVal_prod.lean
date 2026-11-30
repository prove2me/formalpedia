-- Prove2me | Theorems.hex_d6.hex_65.Thm_GlobalTheory_RelativeLengthSpanDet_addVal_prod
-- name    : GlobalTheory.RelativeLengthSpanDet.addVal_prod
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:48:48.398842+00:00
-- url     : https://prove2.me/theorems/d6652b63-0083-41a5-8e7e-2ce7c614a7bb
-- title:
--   Relative Length Span Det: add Val prod
-- statement:
--   The Relative Length Span Det construction uses the add Val prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/RelLengthSpanEqAddValDet.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/RelLengthSpanEqAddValDet.lean#L12-L16

import Definitions.hex_10.hex_73.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_LengthCommensurableMapIffOfInjective
import Definitions.hex_05.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelLengthSpanEqAddValDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RelativeLengthSpanDet
open IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι]

theorem GlobalTheory.RelativeLengthSpanDet.addVal_prod (s : Finset ι) (c : ι → R) :
    addVal R (∏ i ∈ s, c i) = ∑ i ∈ s, addVal R (c i) := by sorry
