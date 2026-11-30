-- Prove2me | Theorems.hex_aa.hex_ba.Thm_GlobalTheory_CompanionTheory_WaveMult_hasCompactSupport_of_isBump
-- name    : GlobalTheory.CompanionTheory.WaveMult.hasCompactSupport_of_isBump
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:56:04.151497+00:00
-- url     : https://prove2.me/theorems/aaba4796-03a4-4a7c-b7c8-88b2db8b0ae9
-- title:
--   Wave Mult: has Compact Support of is Bump
-- statement:
--   The Wave Mult construction uses the has Compact Support of is Bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpConvolutionSupport.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BumpConvolutionSupport.lean#L18-L21

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_5a.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpConvolutionSupport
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

theorem GlobalTheory.CompanionTheory.WaveMult.hasCompactSupport_of_isBump {g : ℝ → ℝ} {T : ℝ} (hg : IsBump g T) : HasCompactSupport g := by sorry
