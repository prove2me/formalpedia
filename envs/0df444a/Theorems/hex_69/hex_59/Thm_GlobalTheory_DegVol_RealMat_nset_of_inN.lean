-- Prove2me | Theorems.hex_69.hex_59.Thm_GlobalTheory_DegVol_RealMat_nset_of_inN
-- name    : GlobalTheory.DegVol.RealMat.nset_of_inN
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:46:45.959134+00:00
-- url     : https://prove2.me/theorems/69594d17-64f2-52dc-b2fd-7c718ad2b4e8
-- title:
--   Real Mat: nset of in N
-- statement:
--   The Real Mat construction uses the nset of in N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoordOfMemXa.lean#L218-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoordOfMemXa.lean#L218-L256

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

theorem GlobalTheory.DegVol.RealMat.nset_of_inN (h : IsReal H k r σ Φ) (ht : ∀ a, t a ≠ 0)
    (he : ∀ a, Φ (F.e a.castSucc) = t a • bvec (eI k r a)) {s : V →ₗ[K] V} {m : Mat k r}
    (hm : ∀ x, m *ᵥ Φ x = Φ (s x)) (hs : F.InN s) : m ∈ Nset k r := by sorry
