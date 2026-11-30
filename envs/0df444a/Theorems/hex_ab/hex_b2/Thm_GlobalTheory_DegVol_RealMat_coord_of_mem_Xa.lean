-- Prove2me | Theorems.hex_ab.hex_b2.Thm_GlobalTheory_DegVol_RealMat_coord_of_mem_Xa
-- name    : GlobalTheory.DegVol.RealMat.coord_of_mem_Xa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:28:39.427914+00:00
-- url     : https://prove2.me/theorems/abb24c29-f223-5871-bb53-fe5fd598a188
-- title:
--   Real Mat: coord of mem Xa
-- statement:
--   The Real Mat construction uses the coord of mem Xa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoordOfMemXa.lean#L163-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoordOfMemXa.lean#L163-L175

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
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
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RealMat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {k r : ℕ} {σ : K →+* ℂ} {Φ : V → Fin (2 * r + k + 1) → ℂ}
variable {F : FlagD H r} {t : Fin r → ℂ}

theorem GlobalTheory.DegVol.RealMat.coord_of_mem_Xa (h : IsReal H k r σ Φ) (he : ∀ a, Φ (F.e a.castSucc) = t a • bvec (eI k r a)) {a : ℕ} {y : V}
    (hy : y ∈ F.Xa a) (i : Fin (2 * r + k + 1)) (hi : a ≤ i.val) : Φ y i = 0 := by sorry
