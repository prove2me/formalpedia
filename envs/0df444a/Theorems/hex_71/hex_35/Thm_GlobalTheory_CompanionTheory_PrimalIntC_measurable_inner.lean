-- Prove2me | Theorems.hex_71.hex_35.Thm_GlobalTheory_CompanionTheory_PrimalIntC_measurable_inner
-- name    : GlobalTheory.CompanionTheory.PrimalIntC.measurable_inner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:36.335228+00:00
-- url     : https://prove2.me/theorems/713569b3-aca0-54bc-b926-a6e999fc65e2
-- title:
--   Primal Int C: measurable inner
-- statement:
--   The Primal Int C construction uses the measurable inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L115-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L115-L136

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC

theorem GlobalTheory.CompanionTheory.PrimalIntC.measurable_inner {P : Type*} [MeasurableSpace P] (Ψ : Sw) (H : P → M22)
    (g : P → Matrix (Fin 2) (Fin 2) ℂ) (hH : Measurable H)
    (hg : ∀ i j, Measurable fun p => g p i j) (m : ℤ) :
    Measurable fun p : P => ∫ t : ℂ, ph m t * ∫ y : ℂ,
      innQ Ψ 1 (H p) 1 (Matrix.vecMul ![t, t * y] (g p)) * psiC (-y) := by sorry
