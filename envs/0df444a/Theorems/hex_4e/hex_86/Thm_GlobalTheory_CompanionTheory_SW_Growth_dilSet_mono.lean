-- Prove2me | Theorems.hex_4e.hex_86.Thm_GlobalTheory_CompanionTheory_SW_Growth_dilSet_mono
-- name    : GlobalTheory.CompanionTheory.SW.Growth.dilSet_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:45:31.908261+00:00
-- url     : https://prove2.me/theorems/4e86cca9-a6bb-5734-b9c0-0c2e0b09030c
-- title:
--   Growth: dil Set mono
-- statement:
--   The Growth construction uses the dil Set mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneLocalDensitiesProductConverges.lean#L142-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneLocalDensitiesProductConverges.lean#L142-L150

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_96.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPowerStatement
import Definitions.hex_37.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAllStatement
import Definitions.hex_cb.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_LocalMassSeries_HermitianRankOneLocalVolumeStatement
import Definitions.hex_23.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensitiesProductConverges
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Growth
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  {d M : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.CompanionTheory.SW.Growth.dilSet_mono (a t : ℕ) : (dilSet b v a : Set (Fin 1 → Fin M → Fv F v ⊗[F] E)) ⊆ dilSet b v (a * t) := by sorry
