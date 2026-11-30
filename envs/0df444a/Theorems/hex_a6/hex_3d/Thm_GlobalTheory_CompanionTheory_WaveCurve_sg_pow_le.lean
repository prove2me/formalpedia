-- Prove2me | Theorems.hex_a6.hex_3d.Thm_GlobalTheory_CompanionTheory_WaveCurve_sg_pow_le
-- name    : GlobalTheory.CompanionTheory.WaveCurve.sg_pow_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:28:46.26844+00:00
-- url     : https://prove2.me/theorems/a63d0105-a955-529d-b586-72673067b0dd
-- title:
--   Wave Curve: sg pow le
-- statement:
--   The Wave Curve construction uses the sg pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L63-L68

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

theorem GlobalTheory.CompanionTheory.WaveCurve.sg_pow_le (y : ℝ) {k N : ℕ} (hk : k ≤ 4 * N) : ‖sg(y)‖ ^ k ≤ (1 + y ^ 2) ^ N := by sorry
