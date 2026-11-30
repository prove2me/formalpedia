-- Prove2me | Theorems.hex_65.hex_39.Thm_Formalism_MainNotions_SelectionLemmas_Pf_choose_add_mul_one_sub_le_pow_mul_choose_add
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.choose_add_mul_one_sub_le_pow_mul_choose_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:05:45.968049+00:00
-- url     : https://prove2.me/theorems/6539fe48-48b4-4b9a-a28b-d4da5ad016c5
-- title:
--   Pf: choose add mul one sub le pow mul choose add
-- statement:
--   The Pf construction uses the choose add mul one sub le pow mul choose add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FactorialMulChooseEqProdRange.lean#L103-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FactorialMulChooseEqProdRange.lean#L103-L125

import Definitions.hex_56.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestCountOf
import Definitions.hex_ce.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FactorialMulChooseEqProdRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset

theorem Formalism.MainNotions.SelectionLemmas.Pf.choose_add_mul_one_sub_le_pow_mul_choose_add (x y M : ℕ) (s θ : ℝ) (h1 : θ ≤ 1)
    (h : ∀ l < M, ((y : ℝ) + 1 + l) * (1 - θ) ≤ s * ((x : ℝ) + 1 + l)) :
    (((y + M).choose M : ℕ) : ℝ) * (1 - M * θ) ≤ s ^ M * (((x + M).choose M : ℕ) : ℝ) := by sorry
