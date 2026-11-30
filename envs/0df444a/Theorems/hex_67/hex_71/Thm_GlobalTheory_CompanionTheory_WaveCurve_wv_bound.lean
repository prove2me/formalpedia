-- Prove2me | Theorems.hex_67.hex_71.Thm_GlobalTheory_CompanionTheory_WaveCurve_wv_bound
-- name    : GlobalTheory.CompanionTheory.WaveCurve.wv_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:22:32.568042+00:00
-- url     : https://prove2.me/theorems/6771064e-6b0c-52ea-8936-d6dd70a983fa
-- title:
--   Wave Curve: wv bound
-- statement:
--   The Wave Curve construction uses the wv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L142-L144

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))

theorem GlobalTheory.CompanionTheory.WaveCurve.wv_bound (c : ℝ) {N j : ℕ} (hj : j ≤ 4 * N) (t y : ℝ) :
    ‖wv c N j t y‖ ≤ Real.exp (|t| * Real.sqrt (max (c + 1) 0)) := by sorry
