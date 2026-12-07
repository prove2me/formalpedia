-- Prove2me | Theorems.hex_aa.hex_e0.Thm_PositivityTheory_SiegelWeilFormula_MOne_sigR_inclR
-- name    : PositivityTheory.SiegelWeilFormula.MOne.sigR_inclR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:17:01.412649+00:00
-- url     : https://prove2.me/theorems/aae036ba-bf09-5494-bce4-6dcec63d0207
-- title:
--   MOne: sig R incl R
-- statement:
--   The MOne construction uses the sig R incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/MassOneCounts/CountGood.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/MassOneCounts/CountGood.lean#L44-L47

import Definitions.hex_a1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_SWMeasCAll
import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Definitions.hex_7f.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlaces
import Definitions.hex_a0.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_MassOneCounts_SolCountOneOne
import Definitions.hex_eb.hex_f0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_MassOneCounts_FormRes
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedFiniteIntegralStatement
import Definitions.hex_ef.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueRingStructureStatement
import Definitions.hex_51.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedFieldStructureStatement
import Definitions.hex_cd.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerExistenceStatement
import Definitions.hex_9d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlaceStatement
import Definitions.hex_68.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionOneStatement
import Definitions.hex_00.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionTwoStatement
import Definitions.hex_6c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionThreeStatement
import Definitions.hex_f7.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFourStatement
import Definitions.hex_c5.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFiveStatement
import Definitions.hex_cb.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardUnimodularHermitianRepsLevelOneStatement
import Definitions.hex_1b.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_MassOneCounts_CountGood
import Theorems.hex_e7.hex_df.Thm_GlobalTheory_CompanionTheory_SW_BB_InfDens_sigR_inclR
import Theorems.hex_1b.hex_bb.Thm_GlobalTheory_CompanionTheory_SW_HermTop_sigR_inclR
import Theorems.hex_73.hex_d7.Thm_GlobalTheory_CompanionTheory_SW_TransUC_sigR_inclR
import Theorems.hex_bb.hex_14.Thm_PIW_AdelicOrbitU_sigR_inclR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.MOne
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.CompanionTheory.SW.LGPrim
  PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.MOne.sigR_inclR (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (x : E) :
    sigR (Fv F v) σ (inclR (Fv F v) x) = inclR (Fv F v) (σ x) := by sorry
