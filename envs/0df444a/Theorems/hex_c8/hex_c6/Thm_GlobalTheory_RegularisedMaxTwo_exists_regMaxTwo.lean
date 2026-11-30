-- Prove2me | Theorems.hex_c8.hex_c6.Thm_GlobalTheory_RegularisedMaxTwo_exists_regMaxTwo
-- name    : GlobalTheory.RegularisedMaxTwo.exists_regMaxTwo
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:29.886075+00:00
-- url     : https://prove2.me/theorems/c8c6a3ce-e10a-59d9-8aad-2be67ffb43b3
-- title:
--   Regularised Max Two: exists reg Max Two
-- statement:
--   The Regularised Max Two construction uses the exists reg Max Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean#L84-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean#L84-L116

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.RegularisedMaxTwo
open ReciprocityTheory.L2DbarEstimates.Y
noncomputable section

theorem GlobalTheory.RegularisedMaxTwo.exists_regMaxTwo : ∀ η : ℝ, 0 < η → ∃ m : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) m ∧
    ConvexOn ℝ Set.univ m ∧ Monotone m ∧ (∀ a b, max a b ≤ m (a, b) ∧ m (a, b) ≤ max a b + η) ∧
    (∀ a b, b + 2 * η ≤ a → m (a, b) = a) ∧ (∀ a b, a + 2 * η ≤ b → m (a, b) = b) ∧
    ∀ a b c, m (a + c, b + c) = m (a, b) + c := by sorry
