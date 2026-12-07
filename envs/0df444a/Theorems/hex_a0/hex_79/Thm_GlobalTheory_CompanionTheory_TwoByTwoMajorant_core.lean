-- Prove2me | Theorems.hex_a0.hex_79.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_core
-- name    : GlobalTheory.CompanionTheory.TwoByTwoMajorant.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:54.173923+00:00
-- url     : https://prove2.me/theorems/a079f54d-8fe4-573d-9122-573be0ca3859
-- title:
--   Two By Two Majorant: core
-- statement:
--   The Two By Two Majorant construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L70-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L70-L165

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_82.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwoByTwoMajorant

theorem GlobalTheory.CompanionTheory.TwoByTwoMajorant.core {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {N : ℕ} (hN : 4 ≤ N) {x p y u n : ℝ}
    (hx : x ≠ 0) (hyx : |y| ≤ |x|) (hxn : |x| ≤ n) (hpn : |p| ≤ n) :
    |x * u - p * y| ^ (-1 - σ) * (x ^ 2 + y ^ 2) ^ ((2 * σ - 1) / 2) /
      ((1 + n) ^ N * (1 + (x ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2) / |x * u - p * y|) ^ N)
      ≤ 2 * G0 σ x p y u := by sorry
