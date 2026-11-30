-- Prove2me | Theorems.hex_49.hex_97.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_local_refl
-- name    : GlobalTheory.CompanionTheory.SW.OrbitSection.local_refl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:16:17.210014+00:00
-- url     : https://prove2.me/theorems/499761df-91ad-5232-8c3b-c52dcc1bfcce
-- title:
--   Orbit Section: local refl
-- statement:
--   The Orbit Section construction uses the local refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneGramMeasurableSection.lean#L263-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneGramMeasurableSection.lean#L263-L301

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
variable {K : Type} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.SW.OrbitSection.local_refl [TopologicalSpace K] [IsTopologicalRing K] (τ : K →+* K) (hτc : Continuous τ)
    (hτ : ∀ a, τ (τ a) = a) (J : Matrix n n K) (hJ : ∀ i j, τ (J j i) = J i j)
    (hU : IsOpenEmbedding (Units.val : Kˣ → K)) (h2 : IsUnit (2 : K)) (u : n → K)
    (hu : IsUnit (hform τ J u u)) :
    ∃ U : Set (n → K), IsOpen U ∧ u ∈ U ∧
      ∃ t : {v : n → K // v ∈ U ∧ hform τ J v v = hform τ J u u} → UJ τ J, Continuous t ∧
        ∀ v, (((t v : UJ τ J) : GL n K) : Matrix n n K).mulVec (-u) = v.1 := by sorry
