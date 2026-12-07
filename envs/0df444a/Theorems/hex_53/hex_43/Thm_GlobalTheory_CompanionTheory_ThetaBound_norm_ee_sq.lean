-- Prove2me | Theorems.hex_53.hex_43.Thm_GlobalTheory_CompanionTheory_ThetaBound_norm_ee_sq
-- name    : GlobalTheory.CompanionTheory.ThetaBound.norm_ee_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:04:55.176999+00:00
-- url     : https://prove2.me/theorems/5343422d-4fd1-5e8b-ae51-023ac1169d01
-- title:
--   Theta Bound: norm ee sq
-- statement:
--   The Theta Bound construction uses the norm ee sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L85-L92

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

theorem GlobalTheory.CompanionTheory.ThetaBound.norm_ee_sq (n : ℤ) (z : ℂ) :
    ‖ee ((n : ℂ) ^ 2 * z)‖ = Real.exp (-(2 * π * (n : ℝ) ^ 2 * z.im)) := by sorry
