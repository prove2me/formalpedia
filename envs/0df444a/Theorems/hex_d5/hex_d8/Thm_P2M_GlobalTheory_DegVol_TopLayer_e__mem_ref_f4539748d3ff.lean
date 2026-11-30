-- Prove2me | Theorems.hex_d5.hex_d8.Thm_P2M_GlobalTheory_DegVol_TopLayer_e__mem_ref_f4539748d3ff
-- name    : P2M_GlobalTheory_DegVol_TopLayer_e__mem_ref_f4539748d3ff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:15.323868+00:00
-- url     : https://prove2.me/theorems/d5d86aa0-a4bb-53cb-868c-ccb47772aa22
-- title:
--   P2 M Global Theory Deg Vol Top Layer e  mem ref f4539748d3ff: P2 M Global Theory Deg Vol Top Layer e  mem ref f4539748d3ff
-- statement:
--   The P2 M Global Theory Deg Vol Top Layer e  mem ref f4539748d3ff construction uses the P2 M Global Theory Deg Vol Top Layer e  mem ref f4539748d3ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsBlockOfFrame.lean#L277-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsBlockOfFrame.lean#L277-L281

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.TopLayer
open Formalism.HermitianLatticeCounting.P GlobalTheory.DegCnt.NFGeom GlobalTheory.DegCnt.PosJ
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
variable {N}
variable (N)
variable {N}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (N) (L : Submodule (𝓞 K) V)

theorem P2M_GlobalTheory_DegVol_TopLayer_e__mem_ref_f4539748d3ff (a : Fin r) (ha : a.val < N.j) {t : K} (ht : t ∈ N.aa a) : t • N.F'.e a.castSucc ∈ N.Ref L := by sorry

alias «GlobalTheory».«DegVol».«TopLayer».«e'_mem_ref» := P2M_GlobalTheory_DegVol_TopLayer_e__mem_ref_f4539748d3ff
