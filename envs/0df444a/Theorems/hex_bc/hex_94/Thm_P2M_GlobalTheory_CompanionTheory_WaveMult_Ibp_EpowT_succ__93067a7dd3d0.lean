-- Prove2me | Theorems.hex_bc.hex_94.Thm_P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_EpowT_succ__93067a7dd3d0
-- name    : P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_EpowT_succ__93067a7dd3d0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:12.583943+00:00
-- url     : https://prove2.me/theorems/bc944228-7d91-5595-99da-7dd77748cc7a
-- title:
--   P2 M Global Theory Companion Theory Wave Mult Ibp Epow T succ  93067a7dd3d0: P2 M Global Theory Companion Theory Wave Mult Ibp Epow T succ  93067a7dd3d0
-- statement:
--   The P2 M Global Theory Companion Theory Wave Mult Ibp Epow T succ  93067a7dd3d0 construction uses the P2 M Global Theory Companion Theory Wave Mult Ibp Epow T succ  93067a7dd3d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpowTSucc.lean#L178-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpowTSucc.lean#L178-L205

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_1c.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpowTSucc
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.Ibp
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_EpowT_succ__93067a7dd3d0 (hR : RCalc) (s : Bool) (m : ℕ) (a b : Fin n) {h : Mat n → V}
    (hh : ContDiffOn ℝ ∞ h (GLs n)) :
    Set.EqOn (EpowT s (m + 1) b a h) (∑ c, EpowT s m b c (Eu s a c h)) (GLs n) := by sorry

alias «GlobalTheory».«CompanionTheory».«WaveMult».«Ibp».«EpowT_succ'» := P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_EpowT_succ__93067a7dd3d0
