-- Prove2me | Theorems.hex_9d.hex_fd.Thm_GlobalTheory_CompanionTheory_PrimalIntC_bound_of_det_ne
-- name    : GlobalTheory.CompanionTheory.PrimalIntC.bound_of_det_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:22:22.585631+00:00
-- url     : https://prove2.me/theorems/9dfdadf6-6f21-5852-80ae-312d46f52a69
-- title:
--   Primal Int C: bound of det ne
-- statement:
--   The Primal Int C construction uses the bound of det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L243-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimitiveIntegrableComplex.lean#L243-L280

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

theorem GlobalTheory.CompanionTheory.PrimalIntC.bound_of_det_ne (N : ℕ) (C K σ J p pN E A c2 c1 nh : ℝ) (hA : 0 < A) (hc : 0 < c2)
    (hnh : 0 ≤ nh) (hc1 : 1 ≤ c1) (hE : 0 ≤ E) (hK : 0 ≤ K) (hp : 0 ≤ p) (hpN : p ≤ pN)
    (hJ : J ≤ C * p * (A ^ 2 / c2 ^ 2) ^ (1 / 2 - σ))
    (hI : pN ≤ K * (A ^ 2)⁻¹ / ((1 + nh) ^ N * (1 + E) ^ N))
    (hcE : c1 ≤ 2 * (1 + E)) :
    A⁻¹ * J ≤ (|C| * K * 2 ^ N) *
      (A ^ (-2 - 2 * σ) * c2 ^ (2 * σ - 1) / ((1 + nh) ^ N * c1 ^ N)) := by sorry
