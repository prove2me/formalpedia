-- Prove2me | Theorems.hex_c7.hex_68.Thm_GlobalTheory_CompanionTheory_WaveCurve_Decay_ct_pow
-- name    : GlobalTheory.CompanionTheory.WaveCurve.Decay.ct_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:29:34.901238+00:00
-- url     : https://prove2.me/theorems/c7688e5e-7dc2-5e31-817e-7031d1cdea40
-- title:
--   Decay: ct pow
-- statement:
--   The Decay construction uses the ct pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PaleyWienerDecay.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PaleyWienerDecay.lean#L64-L72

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

theorem GlobalTheory.CompanionTheory.WaveCurve.Decay.ct_pow (m : ℕ) {φ : ℝ → ℝ} (h : Tst φ) :
    ∃ ψ, Tst ψ ∧ ∀ y : ℝ, (y : ℂ) ^ m * ct φ y = ct ψ y := by sorry
