-- Prove2me | Theorems.hex_7f.hex_59.Thm_GlobalTheory_CompanionTheory_LevBd_sum_sum_ite_unique
-- name    : GlobalTheory.CompanionTheory.LevBd.sum_sum_ite_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:55:01.818319+00:00
-- url     : https://prove2.me/theorems/7f593067-8161-5640-a6e0-636bf35a9108
-- title:
--   Lev Bd: sum sum ite unique
-- statement:
--   The Lev Bd construction uses the sum sum ite unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L28-L37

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

theorem GlobalTheory.CompanionTheory.LevBd.sum_sum_ite_unique {M : Type*} [AddCommMonoid M] (P : Bool → ι → Prop) [∀ t b, Decidable (P t b)]
    (g : Bool → ι → M) (u : Bool) (c : ι) (h : ∀ t b, P t b → t = u ∧ b = c) :
    (∑ t, ∑ b, if P t b then g t b else 0) = if P u c then g u c else 0 := by sorry
