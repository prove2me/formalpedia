-- Prove2me | Theorems.hex_db.hex_2e.Thm_GlobalTheory_CompanionTheory_PrimalIntC_height_power
-- name    : GlobalTheory.CompanionTheory.PrimalIntC.height_power
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:40.425637+00:00
-- url     : https://prove2.me/theorems/db2efd65-9839-5288-b3d3-48fdbedb559b
-- title:
--   Primal Int C: height power
-- statement:
--   The Primal Int C construction uses the height power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L211-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L211-L222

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

theorem GlobalTheory.CompanionTheory.PrimalIntC.height_power (A c2 σ : ℝ) (hA : 0 < A) (hc : 0 < c2) :
    (A ^ 2 / c2 ^ 2) ^ (1 / 2 - σ) = A ^ (1 - 2 * σ) * c2 ^ (2 * σ - 1) := by sorry
