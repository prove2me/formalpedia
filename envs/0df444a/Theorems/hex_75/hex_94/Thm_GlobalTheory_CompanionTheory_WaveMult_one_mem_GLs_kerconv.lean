-- Prove2me | Theorems.hex_75.hex_94.Thm_GlobalTheory_CompanionTheory_WaveMult_one_mem_GLs_kerconv
-- name    : GlobalTheory.CompanionTheory.WaveMult.one_mem_GLs_kerconv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:31:02.929873+00:00
-- url     : https://prove2.me/theorems/75948442-a28c-5a90-b7f2-381546ccb457
-- title:
--   Wave Mult: one mem GLs kerconv
-- statement:
--   The Wave Mult construction uses the one mem GLs kerconv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelConvolution.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelConvolution.lean#L54-L56

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_8b.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelCompositionStatement
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqSumOfKernel
import Definitions.hex_cc.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralConvApplyEq
import Definitions.hex_f6.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KRegConv
import Definitions.hex_4b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvRightEquivariant
import Definitions.hex_e3.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelConvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult

theorem GlobalTheory.CompanionTheory.WaveMult.one_mem_GLs_kerconv (n : ℕ) : (1 : Mat n) ∈ GLs n := by sorry
