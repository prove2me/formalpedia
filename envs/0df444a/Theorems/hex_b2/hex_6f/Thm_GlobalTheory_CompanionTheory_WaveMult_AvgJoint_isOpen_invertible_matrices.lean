-- Prove2me | Theorems.hex_b2.hex_6f.Thm_GlobalTheory_CompanionTheory_WaveMult_AvgJoint_isOpen_invertible_matrices
-- name    : GlobalTheory.CompanionTheory.WaveMult.AvgJoint.isOpen_invertible_matrices
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:28:10.498083+00:00
-- url     : https://prove2.me/theorems/b26fc858-ed38-51c3-b95d-c15748241db0
-- title:
--   Avg Joint: is Open invertible matrices
-- statement:
--   The Avg Joint construction uses the is Open invertible matrices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenInvertibleMatrices.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenInvertibleMatrices.lean#L16-L18

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d3.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenInvertibleMatrices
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
open scoped ContDiff ComplexConjugate InnerProductSpace Convolution
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.AvgJoint

theorem GlobalTheory.CompanionTheory.WaveMult.AvgJoint.isOpen_invertible_matrices (n : ℕ) : IsOpen (GLs n) := by sorry
