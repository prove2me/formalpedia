-- Prove2me | Theorems.hex_b6.hex_2c.Thm_GlobalTheory_CompanionTheory_SW_FactS_OpenFactor_map_comap_of_carried
-- name    : GlobalTheory.CompanionTheory.SW.FactS.OpenFactor.map_comap_of_carried
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:48:34.918114+00:00
-- url     : https://prove2.me/theorems/b62c54d6-e5da-5fc1-88e9-d8a69eae2134
-- title:
--   Open Factor: map comap of carried
-- statement:
--   The Open Factor construction uses the map comap of carried property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedProductHaarMeasure.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedProductHaarMeasure.lean#L15-L18

import Mathlib
import Definitions.hex_f3.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilOrbitalMeasure
import Definitions.hex_f0.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHaarMeasure
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.FactS GlobalTheory.CompanionTheory.SW.FactS.OpenFactor
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem GlobalTheory.CompanionTheory.SW.FactS.OpenFactor.map_comap_of_carried {e : Y → X} (he : MeasurableEmbedding e) {μ : Measure X}
    (hμ : μ (Set.range e)ᶜ = 0) : (μ.comap e).map e = μ := by sorry
