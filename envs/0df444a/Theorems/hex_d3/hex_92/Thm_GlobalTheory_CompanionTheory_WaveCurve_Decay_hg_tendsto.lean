-- Prove2me | Theorems.hex_d3.hex_92.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_hg_tendsto
-- name    : GlobalTheory.CompanionTheory.WaveCurve.Decay.hg_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:48.35429+00:00
-- url     : https://prove2.me/theorems/d3929a36-ef0e-581e-b824-ed350d07b297
-- title:
--   Decay: hg tendsto
-- statement:
--   The Decay construction uses the hg tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PaleyWienerDecay.lean#L133-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PaleyWienerDecay.lean#L133-L145

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Definitions.hex_ae.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PaleyWienerDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ZeroAtInfty ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve GlobalTheory.CompanionTheory.WaveCurve.Decay
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.WaveCurve
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))

theorem GlobalTheory.CompanionTheory.WaveCurve.Decay.hg_tendsto {g : ℝ → ℝ} (h : Tst g) (c : ℝ) (m : ℕ) :
    Tendsto (fun y : ℝ => (y : ℂ) ^ m * hg c g y) (cocompact ℝ) (𝓝 0) := by sorry
