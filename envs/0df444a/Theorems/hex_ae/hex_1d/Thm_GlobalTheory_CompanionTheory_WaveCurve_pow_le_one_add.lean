-- Prove2me | Theorems.hex_ae.hex_1d.Thm_GlobalTheory_CompanionTheory_WaveCurve_pow_le_one_add
-- name    : GlobalTheory.CompanionTheory.WaveCurve.pow_le_one_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:28:47.226299+00:00
-- url     : https://prove2.me/theorems/ae1d2c80-2ebb-599b-9855-3cd647cf368a
-- title:
--   Wave Curve: pow le one add
-- statement:
--   The Wave Curve construction uses the pow le one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L53-L61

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

theorem GlobalTheory.CompanionTheory.WaveCurve.pow_le_one_add (a : ℝ) (ha : 0 ≤ a) {k N : ℕ} (hk : k ≤ 4 * N) :
    a ^ k ≤ (1 + a ^ 4) ^ N := by sorry
