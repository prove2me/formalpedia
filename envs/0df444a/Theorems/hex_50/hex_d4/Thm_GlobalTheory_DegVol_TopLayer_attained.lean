-- Prove2me | Theorems.hex_50.hex_d4.Thm_GlobalTheory_DegVol_TopLayer_attained
-- name    : GlobalTheory.DegVol.TopLayer.attained
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:52:31.997833+00:00
-- url     : https://prove2.me/theorems/50d46361-7ea8-588a-976c-205e893b50d0
-- title:
--   Top Layer: attained
-- statement:
--   The Top Layer construction uses the attained property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsBlockOfFrame.lean#L431-L631
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsBlockOfFrame.lean#L431-L631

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
variable [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {L : Submodule (𝓞 K) V}

theorem GlobalTheory.DegVol.TopLayer.attained {β : Fin r → ℕ} (hβ : IsBlock N β) {a b : Fin r} (hab : a < b) (hb : β a = β b) {t : K}
    (ht : t ∈ ipow N.𝔡 ((a.val : ℤ) - b.val)) : ∃ s ∈ N.Gam (N.Ref L), ∀ c : Fin r,
      s (N.F.e c.castSucc) = N.F.e c.castSucc + (if c = b then t else 0) • N.F.e a.castSucc := by sorry
