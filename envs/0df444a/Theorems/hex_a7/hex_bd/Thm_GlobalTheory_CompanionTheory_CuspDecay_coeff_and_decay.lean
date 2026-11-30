-- Prove2me | Theorems.hex_a7.hex_bd.Thm_GlobalTheory_CompanionTheory_CuspDecay_coeff_and_decay
-- name    : GlobalTheory.CompanionTheory.CuspDecay.coeff_and_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:50:53.105005+00:00
-- url     : https://prove2.me/theorems/a7bd66ac-ebd2-59a1-84c7-81396aca2345
-- title:
--   Cusp Decay: coeff and decay
-- statement:
--   The Cusp Decay construction uses the coeff and decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBoundOfIsBigO.lean#L71-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBoundOfIsBigO.lean#L71-L102

import Mathlib
import Definitions.hex_76.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBoundOfIsBigO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex Filter Asymptotics CongruenceSubgroup ModularFormClass
open scoped Real MatrixGroups Modular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspDecay

theorem GlobalTheory.CompanionTheory.CuspDecay.coeff_and_decay {N : ℕ} [NeZero N] {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [CuspFormClass F (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k] (f : F) (a : ℕ → ℂ)
    (ha : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ)) (f τ)) :
    a 0 = 0 ∧ (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ ((k : ℝ) / 2)) ∧
      ∃ D : ℝ, ∀ τ : ℍ, 1 ≤ τ.im → ‖f τ‖ ≤ D * Real.exp (-τ.im) := by sorry
