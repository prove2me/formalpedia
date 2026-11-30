-- Prove2me | Theorems.hex_6c.hex_8b.Thm_GlobalTheory_CompanionTheory_LevChainRel_triple_sum_reindex_matrix_mul
-- name    : GlobalTheory.CompanionTheory.LevChainRel.triple_sum_reindex_matrix_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:55:09.405161+00:00
-- url     : https://prove2.me/theorems/6c8be4af-69c2-5b9f-ba89-b7fa75c0e5fb
-- title:
--   Lev Chain Rel: triple sum reindex matrix mul
-- statement:
--   The Lev Chain Rel construction uses the triple sum reindex matrix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L71-L81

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

theorem GlobalTheory.CompanionTheory.LevChainRel.triple_sum_reindex_matrix_mul (u : L → L → R) (M N : L → L → ℂ) :
    ∑ l, ∑ k, ∑ l', (M l k * N l' l) • u k l' = ∑ l', ∑ k, ∑ j, (N l' j * M j k) • u k l' := by sorry
