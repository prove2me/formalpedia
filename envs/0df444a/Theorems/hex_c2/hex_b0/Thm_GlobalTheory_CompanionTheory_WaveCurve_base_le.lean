-- Prove2me | Theorems.hex_c2.hex_b0.Thm_GlobalTheory_CompanionTheory_WaveCurve_base_le
-- name    : GlobalTheory.CompanionTheory.WaveCurve.base_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:22:37.572054+00:00
-- url     : https://prove2.me/theorems/c2b0ae43-8587-5f69-8dac-b2bbafc33a2f
-- title:
--   Wave Curve: base le
-- statement:
--   The Wave Curve construction uses the base le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L118-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L118-L140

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

theorem GlobalTheory.CompanionTheory.WaveCurve.base_le (c : ℝ) {N k : ℕ} (hk : k ≤ 4 * N) (t y : ℝ) :
    |cut c y * ((1 + y ^ 2) ^ N)⁻¹| * ‖sg(y)‖ ^ k * Real.exp (|t| * Real.sqrt (max y 0)) ≤
      Real.exp (|t| * Real.sqrt (max (c + 1) 0)) := by sorry
