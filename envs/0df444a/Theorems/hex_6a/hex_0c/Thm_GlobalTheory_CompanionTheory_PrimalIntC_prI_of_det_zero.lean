-- Prove2me | Theorems.hex_6a.hex_0c.Thm_GlobalTheory_CompanionTheory_PrimalIntC_prI_of_det_zero
-- name    : GlobalTheory.CompanionTheory.PrimalIntC.prI_of_det_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:24.224267+00:00
-- url     : https://prove2.me/theorems/6a0ca26e-3c9c-55d9-9685-89b5e15b49b6
-- title:
--   Primal Int C: pr I of det zero
-- statement:
--   The Primal Int C construction uses the pr I of det zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L175-L177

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

theorem GlobalTheory.CompanionTheory.PrimalIntC.prI_of_det_zero (k : ℕ) (Ψ : Sw) (n : ℤ) (s : ℂ) (a : ℂˣ) (h : M22)
    (hd : (Matrix.of h).det = 0) : prI k Ψ n s (a, h) = 0 := by sorry
