-- Prove2me | Theorems.hex_63.hex_08.Thm_GlobalTheory_CompanionTheory_PrimalIntC_norm_prI
-- name    : GlobalTheory.CompanionTheory.PrimalIntC.norm_prI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:47.71504+00:00
-- url     : https://prove2.me/theorems/6308d9a6-e30c-5dd4-abc7-0de90435f664
-- title:
--   Primal Int C: norm pr I
-- statement:
--   The Primal Int C construction uses the norm pr I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L165-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L165-L173

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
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

theorem GlobalTheory.CompanionTheory.PrimalIntC.norm_prI (k : ℕ) (Ψ : Sw) (n : ℤ) (s : ℂ) (a : ℂˣ) (h : M22) :
    ‖prI k Ψ n s (a, h)‖ = ‖(Matrix.of h).det‖⁻¹ *
      (‖W2 k (innQ Ψ 1 h 1) (d2 a * (Matrix.of h)⁻¹)‖ * ‖(a : ℂ)‖ ^ (2 * s.re - 1)) := by sorry
