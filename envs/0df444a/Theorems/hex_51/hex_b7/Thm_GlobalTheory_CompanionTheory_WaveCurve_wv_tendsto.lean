-- Prove2me | Theorems.hex_51.hex_b7.Thm_GlobalTheory_CompanionTheory_WaveCurve_wv_tendsto
-- name    : GlobalTheory.CompanionTheory.WaveCurve.wv_tendsto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:30:09.286075+00:00
-- url     : https://prove2.me/theorems/51b7438f-a621-5972-b54c-78e7022375ab
-- title:
--   Wave Curve: wv tendsto
-- statement:
--   The Wave Curve construction uses the wv tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L173-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L173-L180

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

theorem GlobalTheory.CompanionTheory.WaveCurve.wv_tendsto (c : ℝ) {N j : ℕ} (hj : j + 1 ≤ 4 * N) (t : ℝ) :
    Tendsto (wv c N j t) (cocompact ℝ) (𝓝 0) := by sorry
