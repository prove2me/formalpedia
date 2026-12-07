-- Prove2me | Theorems.hex_d1.hex_78.Thm_GlobalTheory_CompanionTheory_ThetaBound_sum_range_gauss_le
-- name    : GlobalTheory.CompanionTheory.ThetaBound.sum_range_gauss_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:04:36.294277+00:00
-- url     : https://prove2.me/theorems/d178a0ba-14f7-5e17-acca-6f79ef3bcaff
-- title:
--   Theta Bound: sum range gauss le
-- statement:
--   The Theta Bound construction uses the sum range gauss le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L13-L32

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeGaussLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open UpperHalfPlane hiding I
open Complex MeasureTheory Filter Topology
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound

theorem GlobalTheory.CompanionTheory.ThetaBound.sum_range_gauss_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ i ∈ Finset.range N, Real.exp (-a * ((i : ℝ) + 1) ^ 2) ≤ √(π / a) / 2 := by sorry
