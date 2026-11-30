-- Prove2me | Theorems.hex_c2.hex_63.Thm_GlobalTheory_CompanionTheory_SW_Flow_coordEquiv_smul
-- name    : GlobalTheory.CompanionTheory.SW.Flow.coordEquiv_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:12:01.744909+00:00
-- url     : https://prove2.me/theorems/c2638aac-e833-55c9-9e0f-97ec47697c5f
-- title:
--   Flow: coord Equiv smul
-- statement:
--   The Flow construction uses the coord Equiv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HaarScalingUnderFlow.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HaarScalingUnderFlow.lean#L57-L63

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_95.hex_e4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarScalingByRealIdele
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_ea.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarScalingUnderFlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Flow
variable {F E A : Type} [Field F] [Field E] [Algebra F E] [CommRing A] [Algebra F A]

theorem GlobalTheory.CompanionTheory.SW.Flow.coordEquiv_smul {d : ℕ} (b : Module.Basis (Fin d) F E) (n M : ℕ) (a : A)
    (X : Fin n → Fin M → A ⊗[F] E) :
    coordEquiv b n M ((a ⊗ₜ[F] (1 : E)) • X) = fun p => a * coordEquiv b n M X p := by sorry
