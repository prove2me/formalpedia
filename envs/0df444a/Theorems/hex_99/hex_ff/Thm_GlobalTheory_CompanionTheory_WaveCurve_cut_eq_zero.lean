-- Prove2me | Theorems.hex_99.hex_ff.Thm_GlobalTheory_CompanionTheory_WaveCurve_cut_eq_zero
-- name    : GlobalTheory.CompanionTheory.WaveCurve.cut_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:22:39.247344+00:00
-- url     : https://prove2.me/theorems/99ff7d52-01d4-560a-b380-bd75c8157d10
-- title:
--   Wave Curve: cut eq zero
-- statement:
--   The Wave Curve construction uses the cut eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusCurve.lean#L74-L75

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

theorem GlobalTheory.CompanionTheory.WaveCurve.cut_eq_zero {c y : ℝ} (h : c + 1 ≤ y) : cut c y = 0 := by sorry
