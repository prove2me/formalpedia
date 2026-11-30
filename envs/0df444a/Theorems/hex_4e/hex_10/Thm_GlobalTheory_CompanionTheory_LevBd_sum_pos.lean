-- Prove2me | Theorems.hex_4e.hex_10.Thm_GlobalTheory_CompanionTheory_LevBd_sum_pos
-- name    : GlobalTheory.CompanionTheory.LevBd.sum_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:05.19058+00:00
-- url     : https://prove2.me/theorems/4e10cc92-c2dc-5a2e-8e6e-b776074719c3
-- title:
--   Lev Bd: sum pos
-- statement:
--   The Lev Bd construction uses the sum pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L192-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L192-L199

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
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LevBd.sum_pos {M : Type*} [AddCommMonoid M] (g : Pos n → M) :
    ∑ i, g i = ∑ a, ∑ b, if h : a < b then g ⟨(a, b), h⟩ else 0 := by sorry
