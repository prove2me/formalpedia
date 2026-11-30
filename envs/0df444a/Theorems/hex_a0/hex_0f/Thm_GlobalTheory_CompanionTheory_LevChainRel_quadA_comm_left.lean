-- Prove2me | Theorems.hex_a0.hex_0f.Thm_GlobalTheory_CompanionTheory_LevChainRel_quadA_comm_left
-- name    : GlobalTheory.CompanionTheory.LevChainRel.quadA_comm_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:11.483136+00:00
-- url     : https://prove2.me/theorems/a00f6d0d-8877-5178-890b-f232095e2f1d
-- title:
--   Lev Chain Rel: quad A comm left
-- statement:
--   The Lev Chain Rel construction uses the quad A comm left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L50-L53

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {L R : Type*} [Fintype L] [DecidableEq L] [Ring R] [Algebra ℂ R]

theorem GlobalTheory.CompanionTheory.LevChainRel.quadA_comm_left (u : L → L → R) (M : L → L → ℂ) (Y : R) :
    quadA u M * Y - Y * quadA u M = ∑ l : L, ∑ k : L, M l k • (u k l * Y - Y * u k l) := by sorry
