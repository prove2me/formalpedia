-- Prove2me | Theorems.hex_4b.hex_80.Thm_GlobalTheory_DegVol_Cov_covol_of_act
-- name    : GlobalTheory.DegVol.Cov.covol_of_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:47:24.212015+00:00
-- url     : https://prove2.me/theorems/4b8044e3-f87c-5edc-bca8-5b189c6a8a9b
-- title:
--   Cov: covol of act
-- statement:
--   The Cov construction uses the covol of act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianStabiliserCovolumeLe.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianStabiliserCovolumeLe.lean#L19-L26

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_72.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexNeZero
import Definitions.hex_d9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairInnerLatticesUnimodularPrimitive
import Definitions.hex_a1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalSetMeasureCommensurableIndexRatioStatement
import Definitions.hex_b2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeReferenceLatticeStabiliserBoundsStatement
import Definitions.hex_e6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserCovolumeLe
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
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.Cov

theorem GlobalTheory.DegVol.Cov.covol_of_act {G α : Type} [Group G] [MeasurableSpace α] (act : G → α → α) (h1 : ∀ x, act 1 x = x)
    (h2 : ∀ s t x, act (s * t) x = act s (act t x)) (μ : Measure α) (R : Set α) (A B : Subgroup G) (Ω K : Set α)
    (hm : ∀ s, Measurable (act s)) (cA : Countable A) (cB : Countable B) (hR : μ Rᶜ = 0)
    (hinv : ∀ s ∈ A ⊔ B, (∀ x ∈ R, act s x ∈ R) ∧ μ.map (act s) = μ) (hAB : A.relIndex B ≠ 0) (hBA : B.relIndex A ≠ 0)
    (hΩ : MeasurableSet Ω) (hK : MeasurableSet K) (fA : ∀ x ∈ R, ∃! s, s ∈ A ∧ act s x ∈ Ω)
    (fB : ∀ x ∈ R, ∃! s, s ∈ B ∧ act s x ∈ K) : μ K = ENNReal.ofReal (GlobalTheory.HL.invVol A B) * μ Ω := by sorry
