-- Prove2me | Theorems.hex_61.hex_09.Thm_GlobalTheory_CompanionTheory_RgBase_Theta_exists_of_fib_ne
-- name    : GlobalTheory.CompanionTheory.RgBase.Theta.exists_of_fib_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:04.984274+00:00
-- url     : https://prove2.me/theorems/610977e8-57d5-55bc-9ecd-7736219fb58b
-- title:
--   Theta: exists of fib ne
-- statement:
--   The Theta construction uses the exists of fib ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaIdentityOfLocalDensities.lean#L229-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaIdentityOfLocalDensities.lean#L229-L238

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_91.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormula
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_c0.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureIntegralStatement
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_97.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIdentityOfLocalDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBase GlobalTheory.CompanionTheory.RgBase.Theta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {J : Matrix (Fin 1) (Fin 1) E}

theorem GlobalTheory.CompanionTheory.RgBase.Theta.exists_of_fib_ne {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R] [MeasurableSpace R]
    {μ : Measure (Fin 1 → Fin 1 → R ⊗[F] E)} {ν : Measure (HermR R σ 1)}
    {m : HermR R σ 1 → Measure (Fin 1 → Fin 1 → R ⊗[F] E)} (h : IsGramFib R σ J 1 μ ν m) (s : HermR R σ 1)
    {U : Set (Fin 1 → Fin 1 → R ⊗[F] E)} (hU : m s U ≠ 0) :
    ∃ X ∈ U, gramR R σ J X = (s : Matrix (Fin 1) (Fin 1) (R ⊗[F] E)) := by sorry
