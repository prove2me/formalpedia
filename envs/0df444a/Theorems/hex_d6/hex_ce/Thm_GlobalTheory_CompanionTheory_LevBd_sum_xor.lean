-- Prove2me | Theorems.hex_d6.hex_ce.Thm_GlobalTheory_CompanionTheory_LevBd_sum_xor
-- name    : GlobalTheory.CompanionTheory.LevBd.sum_xor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:55.928964+00:00
-- url     : https://prove2.me/theorems/d6ce0e49-a673-5813-a9e6-e6a983c966e1
-- title:
--   Lev Bd: sum xor
-- statement:
--   The Lev Bd construction uses the sum xor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L15-L17

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.LevBd.sum_xor {M : Type*} [AddCommMonoid M] (r : Bool) (f : Bool → M) :
    ∑ s, f (xor r s) = ∑ s, f s := by sorry
