-- Prove2me | Theorems.hex_c1.hex_42.Thm_GlobalTheory_CompanionTheory_WaveCurve_norm_wv_le
-- name    : GlobalTheory.CompanionTheory.WaveCurve.norm_wv_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:23:32.889529+00:00
-- url     : https://prove2.me/theorems/c14285d5-2096-5420-8285-ca0733e850d5
-- title:
--   Wave Curve: norm wv le
-- statement:
--   The Wave Curve construction uses the norm wv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L110-L116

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

theorem GlobalTheory.CompanionTheory.WaveCurve.norm_wv_le (c : ℝ) (N j : ℕ) (t y : ℝ) :
    ‖wv c N j t y‖ ≤ |cut c y * ((1 + y ^ 2) ^ N)⁻¹| * ‖sg(y)‖ ^ j *
      Real.exp (|t| * Real.sqrt (max y 0)) := by sorry
