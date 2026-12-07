-- Prove2me | Theorems.hex_94.hex_dd.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_nm_mul
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.nm_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:41:58.483757+00:00
-- url     : https://prove2.me/theorems/94dd66c9-1bf5-5131-8dc3-77a074c53e3c
-- title:
--   Rank One Siegel Weil: nm mul
-- statement:
--   The Rank One Siegel Weil construction uses the nm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LFunctionSideEquidistribution.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LFunctionSideEquidistribution.lean#L22-L29

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_c4.hex_fe.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryGroupFiniteVolumeStatement
import Definitions.hex_af.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteCovolumeUnimodularStatement
import Definitions.hex_c7.hex_bf.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArithmeticUnitaryGroupDiscreteStatement
import Definitions.hex_a3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleClassCompactRayDecompositionStatement
import Definitions.hex_a1.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionBoundedLargeNormStatement
import Definitions.hex_4f.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaIntegralRayFormulaStatement
import Definitions.hex_3a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesInvariantRationalUnitsStatement
import Definitions.hex_60.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaIntegralRayLimitStatement
import Definitions.hex_3a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneSiegelWeilThetaAverageStatement
import Definitions.hex_eb.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryScalarHasNormOneStatement
import Definitions.hex_7b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayNormAndModuleFormulaStatement
import Definitions.hex_2e.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionSideEquidistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.nm_mul {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {x x' : (AF F ⊗[F] E)ˣ} {n n' : (AF F)ˣ} (h : IsNm σ x n) (h' : IsNm σ x' n') : IsNm σ (x * x') (n * n') := by sorry
