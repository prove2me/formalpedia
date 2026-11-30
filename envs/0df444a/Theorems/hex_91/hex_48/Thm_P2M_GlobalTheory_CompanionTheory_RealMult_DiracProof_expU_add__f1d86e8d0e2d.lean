-- Prove2me | Theorems.hex_91.hex_48.Thm_P2M_GlobalTheory_CompanionTheory_RealMult_DiracProof_expU_add__f1d86e8d0e2d
-- name    : P2M_GlobalTheory_CompanionTheory_RealMult_DiracProof_expU_add__f1d86e8d0e2d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:00.967139+00:00
-- url     : https://prove2.me/theorems/91481ce7-a667-5f7f-b59b-211186c71508
-- title:
--   P2 M Global Theory Companion Theory Real Mult Dirac Proof exp U add  f1d86e8d0e2d: P2 M Global Theory Companion Theory Real Mult Dirac Proof exp U add  f1d86e8d0e2d
-- statement:
--   The P2 M Global Theory Companion Theory Real Mult Dirac Proof exp U add  f1d86e8d0e2d construction uses the P2 M Global Theory Companion Theory Real Mult Dirac Proof exp U add  f1d86e8d0e2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiracKHolds.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiracKHolds.lean#L19-L24

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_7b.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVectorStatement
import Definitions.hex_16.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParthasarathyRaoVaradarajanStatement
import Definitions.hex_80.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiracKHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.InjHw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.DiracProof
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)} {Kf : Fin n → Fin n → Module.End ℂ V}

theorem P2M_GlobalTheory_CompanionTheory_RealMult_DiracProof_expU_add__f1d86e8d0e2d (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) (s t : ℝ) :
    expU X hX (s + t) = expU X hX s * expU X hX t := by sorry

alias «GlobalTheory».«CompanionTheory».«RealMult».«DiracProof».«expU_add'» := P2M_GlobalTheory_CompanionTheory_RealMult_DiracProof_expU_add__f1d86e8d0e2d
