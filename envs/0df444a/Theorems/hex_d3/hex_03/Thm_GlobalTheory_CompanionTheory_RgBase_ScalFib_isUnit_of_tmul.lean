-- Prove2me | Theorems.hex_d3.hex_03.Thm_GlobalTheory_CompanionTheory_RgBase_ScalFib_isUnit_of_tmul
-- name    : GlobalTheory.CompanionTheory.RgBase.ScalFib.isUnit_of_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:03.650472+00:00
-- url     : https://prove2.me/theorems/d303a52c-aac8-5780-8ca3-ae41713c9109
-- title:
--   Scal Fib: is Unit of tmul
-- statement:
--   The Scal Fib construction uses the is Unit of tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarFibrationFormula.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarFibrationFormula.lean#L89-L99

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_35.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFibreMeasureLocal
import Definitions.hex_c0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanBinaryGramDensity
import Definitions.hex_83.hex_c8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneFiberMeasureBlockExtension
import Definitions.hex_80.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarFibrationFormula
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBase GlobalTheory.CompanionTheory.RgBase.ScalFib
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.CompanionTheory.RgBase.ScalFib.isUnit_of_tmul (hσ : IsCMExt F E σ) (R : Type) [CommRing R] [Algebra F R] (n : R)
    (hn : IsUnit (n ⊗ₜ[F] (1 : E))) : IsUnit n := by sorry
