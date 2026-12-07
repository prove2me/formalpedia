-- Prove2me | Theorems.hex_78.hex_57.Thm_GlobalTheory_CompanionTheory_PrimalIntC_col_pos
-- name    : GlobalTheory.CompanionTheory.PrimalIntC.col_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:41.877156+00:00
-- url     : https://prove2.me/theorems/7857f024-9439-5e89-ba7b-96787327909c
-- title:
--   Primal Int C: col pos
-- statement:
--   The Primal Int C construction uses the col pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L185-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L185-L191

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

theorem GlobalTheory.CompanionTheory.PrimalIntC.col_pos (h : M22) (hd : (Matrix.of h).det ≠ 0) : 0 < ‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2 := by sorry
