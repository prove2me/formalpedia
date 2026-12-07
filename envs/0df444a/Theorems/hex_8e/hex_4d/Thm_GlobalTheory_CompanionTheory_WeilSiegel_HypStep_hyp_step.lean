-- Prove2me | Theorems.hex_8e.hex_4d.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_hyp_step
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.hyp_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:37:16.650356+00:00
-- url     : https://prove2.me/theorems/8e4d5c68-f226-539b-9600-2871f5eda4ed
-- title:
--   Hyp Step: hyp step
-- statement:
--   The Hyp Step construction uses the hyp step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeil/ArchimedeanSiegelWeil/PlaceIntegrals/ZeroBlockCoefficientRankIncrease.lean#L78-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeil/ArchimedeanSiegelWeil/PlaceIntegrals/ZeroBlockCoefficientRankIncrease.lean#L78-L250

import Mathlib
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMMemFramesEIff
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_6d.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeZeroRankOneOfThreeLeStatement
import Definitions.hex_fa.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsStandardLocalMeasures
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_f5.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFibreMeasuresArchimedeanGramMapStatement
import Definitions.hex_01.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_GramMapFibreExistence
import Definitions.hex_c4.hex_fe.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryGroupFiniteVolumeStatement
import Definitions.hex_47.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliableStatement
import Definitions.hex_70.hex_e0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TprodComplementSplitFinsetStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_88.hex_d0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PureAdelicFunctionMeasurableStatement
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_d7.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientInductionLeftStatement
import Definitions.hex_f9.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicPlaneUnfoldingIntegralStatement
import Definitions.hex_ce.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovolumeOneEulerProductMeasureExistsStatement
import Definitions.hex_80.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductMeasureCovolumeOneStatement
import Definitions.hex_65.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeStabilizerVolumeAlmostAllStatement
import Definitions.hex_11.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicRankOneGlobalVolumeStatement
import Definitions.hex_0c.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientInductionRight
import Definitions.hex_4a.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductLintegralLimitStatement
import Definitions.hex_fb.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupFiniteProductTailLimitStatement
import Definitions.hex_32.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrameStatement
import Definitions.hex_91.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientRankIncrease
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.hyp_step : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ n : ℕ, 1 ≤ n → 2 * n < M → ∀ (h₀ : ∀ a b : Fin n, σ ((0 : Matrix (Fin n) (Fin n) E) b a) = (0 : Matrix (Fin n) (Fin n) E) a b) (h₁ : ∀ a b : Fin (n + 1), σ ((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) E) b a) = (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) E) a b), (framesE σ J (0 : Matrix (Fin n) (Fin n) E)).Nonempty → SWFree σ J (0 : Matrix (Fin n) (Fin n) E) h₀ → SWFree σ (hypOne J) (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) E) h₁ := by sorry
