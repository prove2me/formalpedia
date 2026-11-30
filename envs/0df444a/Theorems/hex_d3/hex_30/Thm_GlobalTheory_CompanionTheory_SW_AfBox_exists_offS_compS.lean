-- Prove2me | Theorems.hex_d3.hex_30.Thm_GlobalTheory_CompanionTheory_SW_AfBox_exists_offS_compS
-- name    : GlobalTheory.CompanionTheory.SW.AfBox.exists_offS_compS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:10:26.235971+00:00
-- url     : https://prove2.me/theorems/d330c907-de47-5f7f-81bf-d9e5ceb7fdc9
-- title:
--   Af Box: exists off S comp S
-- statement:
--   The Af Box construction uses the exists off S comp S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/FiniteAdeleHaarPiRestrictedProduct.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/FiniteAdeleHaarPiRestrictedProduct.lean#L114-L120

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_51.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProduct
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.AfBox
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SW.AfBox.exists_offS_compS (ι : Type) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : ∀ v : S, ι → Fv F v.1) : ∃ h ∈ offS (F := F) ι S, compS ι S h = t := by sorry
