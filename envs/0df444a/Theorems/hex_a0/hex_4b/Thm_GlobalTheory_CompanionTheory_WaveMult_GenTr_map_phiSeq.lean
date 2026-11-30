-- Prove2me | Theorems.hex_a0.hex_4b.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_map_phiSeq
-- name    : GlobalTheory.CompanionTheory.WaveMult.GenTr.map_phiSeq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:22:49.036359+00:00
-- url     : https://prove2.me/theorems/a04be79d-92af-547d-b2a8-20afcb010ea2
-- title:
--   Gen Tr: map phi Seq
-- statement:
--   The Gen Tr construction uses the map phi Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorCenterExpansion.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorCenterExpansion.lean#L35-L42

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrETransposeEqPhiSeq
import Definitions.hex_8c.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegationStatement
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorCenterExpansion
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.GenTr
variable {A B : Type} [Ring A] [Ring B]

theorem GlobalTheory.CompanionTheory.WaveMult.GenTr.map_phiSeq (φ : A →+* B) (N : A) (τ : ℕ → A) (m : ℕ) :
    φ (phiSeq N τ m) = phiSeq (φ N) (φ ∘ τ) m := by sorry
