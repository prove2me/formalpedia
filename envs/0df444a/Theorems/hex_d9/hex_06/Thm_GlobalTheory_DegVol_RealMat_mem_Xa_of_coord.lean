-- Prove2me | Theorems.hex_d9.hex_06.Thm_GlobalTheory_DegVol_RealMat_mem_Xa_of_coord
-- name    : GlobalTheory.DegVol.RealMat.mem_Xa_of_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:46:44.343141+00:00
-- url     : https://prove2.me/theorems/d906ba06-b6fa-529f-bd24-6b961ec48916
-- title:
--   Real Mat: mem Xa of coord
-- statement:
--   The Real Mat construction uses the mem Xa of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoordOfMemXa.lean#L181-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoordOfMemXa.lean#L181-L216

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

theorem GlobalTheory.DegVol.RealMat.mem_Xa_of_coord (h : IsReal H k r σ Φ) (ht : ∀ a, t a ≠ 0)
    (he : ∀ a, Φ (F.e a.castSucc) = t a • bvec (eI k r a)) {a : ℕ} (har : a ≤ r) {y : V}
    (hy : ∀ i : Fin (2 * r + k + 1), a ≤ i.val → Φ y i = 0) : y ∈ F.Xa a := by sorry
