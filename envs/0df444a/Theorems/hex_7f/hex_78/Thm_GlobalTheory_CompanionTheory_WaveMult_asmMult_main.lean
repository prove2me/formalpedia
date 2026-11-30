-- Prove2me | Theorems.hex_7f.hex_78.Thm_GlobalTheory_CompanionTheory_WaveMult_asmMult_main
-- name    : GlobalTheory.CompanionTheory.WaveMult.asmMult_main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:33:29.911149+00:00
-- url     : https://prove2.me/theorems/7f785299-4f51-5a29-ae52-9e1fd45887ce
-- title:
--   Wave Mult: asm Mult main
-- statement:
--   The Wave Mult construction uses the asm Mult main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AsmMultMain.lean#L25-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AsmMultMain.lean#L25-L75

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_78.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpConvolutionSupportStatement
import Definitions.hex_d8.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoshTransformConvolutionStatement
import Definitions.hex_76.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoshTransformCasimirRealStatement
import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelConvolutionStatement
import Definitions.hex_e7.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelWordOrderSwapStatement
import Definitions.hex_f6.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierLinearStatement
import Definitions.hex_cf.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierOnEigenfunctionStatement
import Definitions.hex_92.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelDecompositionStatement
import Definitions.hex_13.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AsmMultMain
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult

theorem GlobalTheory.CompanionTheory.WaveMult.asmMult_main : AsmMult := by sorry
