-- Prove2me | Theorems.hex_ab.hex_4f.Thm_GlobalTheory_CompanionTheory_ThetaBound_dom_add_one
-- name    : GlobalTheory.CompanionTheory.ThetaBound.dom_add_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:06.349974+00:00
-- url     : https://prove2.me/theorems/ab4f2a79-c724-5e1d-bfb5-7237d3fd992a
-- title:
--   Theta Bound: dom add one
-- statement:
--   The Theta Bound construction uses the dom add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean#L45-L48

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

theorem GlobalTheory.CompanionTheory.ThetaBound.dom_add_one (ν : ℕ) (y : ℝ) (i : ℕ) :
    dom ν y ((i : ℤ) + 1) = y ^ (-(ν : ℝ) / 2) * Real.exp (-(π * y) * ((i : ℝ) + 1) ^ 2) := by sorry
