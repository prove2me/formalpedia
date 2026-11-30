-- Prove2me | Theorems.hex_4e.hex_e5.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_map_bco
-- name    : GlobalTheory.CompanionTheory.WaveMult.GenTr.map_bco
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:55.179145+00:00
-- url     : https://prove2.me/theorems/4ee5b4d4-6d50-5082-8b22-00e0c3336059
-- title:
--   Gen Tr: map bco
-- statement:
--   The Gen Tr construction uses the map bco property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorCenterExpansion.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorCenterExpansion.lean#L25-L29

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

theorem GlobalTheory.CompanionTheory.WaveMult.GenTr.map_bco (φ : A →+* B) (N : A) (τ : ℕ → A) (m j : ℕ) :
    φ (bco N τ m j) = bco (φ N) (φ ∘ τ) m j := by sorry
