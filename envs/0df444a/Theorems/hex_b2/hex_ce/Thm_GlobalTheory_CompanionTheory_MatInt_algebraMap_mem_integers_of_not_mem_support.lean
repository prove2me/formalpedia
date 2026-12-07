-- Prove2me | Theorems.hex_b2.hex_ce.Thm_GlobalTheory_CompanionTheory_MatInt_algebraMap_mem_integers_of_not_mem_support
-- name    : GlobalTheory.CompanionTheory.MatInt.algebraMap_mem_integers_of_not_mem_support
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:48:37.380361+00:00
-- url     : https://prove2.me/theorems/b2cec36e-cb18-5198-93b7-ff0dbedf52f6
-- title:
--   Mat Int: algebra Map mem integers of not mem support
-- statement:
--   The Mat Int construction uses the algebra Map mem integers of not mem support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixPreservesIntegersAlmostAll.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixPreservesIntegersAlmostAll.lean#L14-L21

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b1.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordForm
import Definitions.hex_df.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanHaarScalingNorm
import Definitions.hex_7b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAdelicHaarCovolumeOne
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_e2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualProdIff
import Definitions.hex_30.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixPreservesIntegersAlmostAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatInt

theorem GlobalTheory.CompanionTheory.MatInt.algebraMap_mem_integers_of_not_mem_support (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : F) (h : v ∉ HeightOneSpectrum.Support (𝓞 F) a) :
    algebraMap F (Fv F v) a ∈ v.adicCompletionIntegers F := by sorry
