-- Prove2me | Theorems.hex_b1.hex_b0.Thm_GlobalTheory_CompanionTheory_SobGL_sobG
-- name    : GlobalTheory.CompanionTheory.SobGL.sobG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:42.27927+00:00
-- url     : https://prove2.me/theorems/b1b011bf-96b4-55b4-9736-7022f00410ed
-- title:
--   Sob GL: sob G
-- statement:
--   The Sob GL construction uses the sob G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevInequalityOnGroup.lean#L59-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevInequalityOnGroup.lean#L59-L163

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_f4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCubeStatement
import Definitions.hex_69.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWordsStatement
import Definitions.hex_bb.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarChartIntegralComparisonStatement
import Definitions.hex_12.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevelStatement
import Definitions.hex_d8.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmoothStatement
import Definitions.hex_a7.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateRightDerivativeStatement
import Definitions.hex_ff.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPartialEqRightWordStatement
import Definitions.hex_88.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevInequalityOnGroup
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
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.SobGL.sobG : PositivityTheory.RgBcC.SobG := by sorry
