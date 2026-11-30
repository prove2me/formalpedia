-- Prove2me | Theorems.hex_b4.hex_25.Thm_GlobalTheory_CompanionTheory_WaveLoc_step_contDiff
-- name    : GlobalTheory.CompanionTheory.WaveLoc.step_contDiff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:29:38.941564+00:00
-- url     : https://prove2.me/theorems/b42512a0-563b-5294-b789-aa78b67775ad
-- title:
--   Wave Loc: step cont Diff
-- statement:
--   The Wave Loc construction uses the step cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelLocalization.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelLocalization.lean#L34-L35

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_55.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoSmul
import Definitions.hex_fa.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff ZeroAtInfty InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveLoc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveLoc.step_contDiff (r : ℝ) : ContDiff ℝ ∞ (step r) := by sorry
