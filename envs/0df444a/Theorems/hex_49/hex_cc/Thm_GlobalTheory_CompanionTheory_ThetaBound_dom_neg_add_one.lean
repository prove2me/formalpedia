-- Prove2me | Theorems.hex_49.hex_cc.Thm_GlobalTheory_CompanionTheory_ThetaBound_dom_neg_add_one
-- name    : GlobalTheory.CompanionTheory.ThetaBound.dom_neg_add_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:04:54.815765+00:00
-- url     : https://prove2.me/theorems/49ccbb9e-f5e7-59e2-b6b4-d57b1b5f46e2
-- title:
--   Theta Bound: dom neg add one
-- statement:
--   The Theta Bound construction uses the dom neg add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L50-L55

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

theorem GlobalTheory.CompanionTheory.ThetaBound.dom_neg_add_one (ν : ℕ) (y : ℝ) (i : ℕ) :
    dom ν y (-((i : ℤ) + 1)) = y ^ (-(ν : ℝ) / 2) * Real.exp (-(π * y) * ((i : ℝ) + 1) ^ 2) := by sorry
