-- Prove2me | Theorems.hex_9f.hex_45.Thm_Formalism_MainNotions_SelectionLemmas_Pf_factorial_mul_choose_eq_prod_range
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.factorial_mul_choose_eq_prod_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:43:55.797108+00:00
-- url     : https://prove2.me/theorems/9f455146-4dc4-561e-a655-f3f76198cb82
-- title:
--   Pf: factorial mul choose eq prod range
-- statement:
--   The Pf construction uses the factorial mul choose eq prod range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FactorialMulChooseEqProdRange.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FactorialMulChooseEqProdRange.lean#L94-L101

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.factorial_mul_choose_eq_prod_range (x M : ℕ) :
    ((M.factorial : ℕ) : ℝ) * (((x + M).choose M : ℕ) : ℝ) = ∏ l ∈ Finset.range M, ((x : ℝ) + 1 + l) := by sorry
