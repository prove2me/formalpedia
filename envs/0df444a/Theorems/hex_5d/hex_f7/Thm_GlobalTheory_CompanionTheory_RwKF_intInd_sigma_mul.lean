-- Prove2me | Theorems.hex_5d.hex_f7.Thm_GlobalTheory_CompanionTheory_RwKF_intInd_sigma_mul
-- name    : GlobalTheory.CompanionTheory.RwKF.intInd_sigma_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:01.974323+00:00
-- url     : https://prove2.me/theorems/5df72d0d-4427-536a-a837-87abfe3b86eb
-- title:
--   Rw KF: int Ind sigma mul
-- statement:
--   The Rw KF construction uses the int Ind sigma mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldWeilMaxCompactFixedVector.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldWeilMaxCompactFixedVector.lean#L71-L73

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorHalfNeZero
import Definitions.hex_45.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsQuadCharUnramified
import Definitions.hex_37.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdChEOfOrdUnif
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_75.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilMaxCompactFixedVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th Ad3.K.GL2LocalData
open GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RwKF
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.RwKF.intInd_sigma_mul (σ : E ≃ₐ[F] E) {e : F} (he : modulus e = 1) (z : E) :
    intInd (σ z * algebraMap F E e) = intInd z := by sorry
