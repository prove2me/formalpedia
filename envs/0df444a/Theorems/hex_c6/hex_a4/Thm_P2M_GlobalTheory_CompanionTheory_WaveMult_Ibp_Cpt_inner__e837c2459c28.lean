-- Prove2me | Theorems.hex_c6.hex_a4.Thm_P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_Cpt_inner__e837c2459c28
-- name    : P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_Cpt_inner__e837c2459c28
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:10.44555+00:00
-- url     : https://prove2.me/theorems/c6a44ec5-c71c-585a-a5df-dc765c74abfa
-- title:
--   P2 M Global Theory Companion Theory Wave Mult Ibp Cpt inner  e837c2459c28: P2 M Global Theory Companion Theory Wave Mult Ibp Cpt inner  e837c2459c28
-- statement:
--   The P2 M Global Theory Companion Theory Wave Mult Ibp Cpt inner  e837c2459c28 construction uses the P2 M Global Theory Companion Theory Wave Mult Ibp Cpt inner  e837c2459c28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorAdjoint.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorAdjoint.lean#L43-L45

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_1c.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpowTSucc
import Definitions.hex_ca.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjoint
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
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_Cpt_inner__e837c2459c28 {f h : Mat n → V} (ch : Cpt h) : Cpt (fun y => ⟪f y, h y⟫_ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«WaveMult».«Ibp».«Cpt_inner'» := P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_Cpt_inner__e837c2459c28
