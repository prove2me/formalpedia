-- Prove2me | Theorems.hex_54.hex_34.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_refl_facts
-- name    : GlobalTheory.CompanionTheory.SW.OrbitSection.refl_facts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:13:35.384228+00:00
-- url     : https://prove2.me/theorems/54343a42-f584-574c-bc66-e7b18a13fb56
-- title:
--   Orbit Section: refl facts
-- statement:
--   The Orbit Section construction uses the refl facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneGramMeasurableSection.lean#L90-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneGramMeasurableSection.lean#L90-L109

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b4.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorInvolutionAlgebraPropertiesStatement
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_f5.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneGramMeasurableSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.OrbitSection
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.SW.OrbitSection.refl_facts (τ : A →+* A) (hτ : ∀ a, τ (τ a) = a) (J : Matrix n n A)
    (hJ : ∀ i j, τ (J j i) = J i j) (p y : n → A) (hyp : hform τ J y y = hform τ J p p)
    (ci : A) (hci : (hform τ J p p - hform τ J y p) * ci = 1) :
    reflM τ J ci (y - p) * reflM τ J (τ ci) (y - p) = 1 ∧
      reflM τ J (τ ci) (y - p) * reflM τ J ci (y - p) = 1 ∧
      cT τ (reflM τ J ci (y - p)) * J * reflM τ J ci (y - p) = J ∧
      (reflM τ J ci (y - p)).mulVec p = y := by sorry
