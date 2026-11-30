-- Prove2me | Theorems.hex_6c.hex_a9.Thm_GlobalTheory_CompanionTheory_SW_Growth_dilSet_unit
-- name    : GlobalTheory.CompanionTheory.SW.Growth.dilSet_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:45:21.996122+00:00
-- url     : https://prove2.me/theorems/6ca990c1-ba9d-5986-863b-a75b44acd037
-- title:
--   Growth: dil Set unit
-- statement:
--   The Growth construction uses the dil Set unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneLocalDensitiesProductConverges.lean#L166-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RankOneLocalDensitiesProductConverges.lean#L166-L173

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

theorem GlobalTheory.CompanionTheory.SW.Growth.dilSet_unit {a : ℕ} (h : (a : 𝓞 F) ∉ v.asIdeal) :
    (dilSet b v a : Set (Fin 1 → Fin M → Fv F v ⊗[F] E)) = latV b v := by sorry
