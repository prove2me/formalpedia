-- Prove2me | Theorems.hex_b5.hex_9d.Thm_ReciprocityTheory_MultiplicativeHeights_exists_entire_of_finite_growth
-- name    : ReciprocityTheory.MultiplicativeHeights.exists_entire_of_finite_growth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:04:32.432711+00:00
-- url     : https://prove2.me/theorems/b59dbf00-834c-4bbe-8b58-e737f7c00290
-- title:
--   Multiplicative Heights: exists entire of finite growth
-- statement:
--   The Multiplicative Heights construction uses the exists entire of finite growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/OnePolyGrowth.lean#L13-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/OnePolyGrowth.lean#L13-L51

import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_66.hex_2a.Def_Lemmata_IterateZero_IterZero
import Definitions.hex_01.hex_21.Def_ReciprocityTheory_SemistableReduction_OnePolyGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Filter Topology Function Metric Polynomial

theorem ReciprocityTheory.MultiplicativeHeights.exists_entire_of_finite_growth (f : ℂ → ℂ) (B : Set ℂ) (A : ℝ) (k : ℕ) (hB : B.Finite)
    (hf : DifferentiableOn ℂ f Bᶜ) (hb : ∀ t ∉ B, ‖f t‖ ≤ A * (1 + ‖t‖) ^ k) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ t ∉ B, g t = f t := by sorry
