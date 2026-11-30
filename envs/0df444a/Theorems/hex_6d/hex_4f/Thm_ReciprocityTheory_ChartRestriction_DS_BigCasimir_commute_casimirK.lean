-- Prove2me | Theorems.hex_6d.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_BigCasimir_commute_casimirK
-- name    : ReciprocityTheory.ChartRestriction.DS.BigCasimir.commute_casimirK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T14:03:08.431164+00:00
-- url     : https://prove2.me/theorems/6d4f2a43-cd50-4475-a230-acba1660d31d
-- title:
--   Big Casimir: commute casimir K
-- statement:
--   The Big Casimir construction uses the commute casimir K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/BochnerInequality/BigCasA.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/BochnerInequality/BigCasA.lean#L54-L57

import Definitions.hex_c8.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_Permute
import Definitions.hex_9c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_BigCasA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.BigCasimir
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.BigCasimir.commute_casimirK {A : Fin n → Fin n → Module.End ℂ X} {Z : Module.End ℂ X}
    (h : ∀ c d, Commute Z (A c d)) : Commute Z (casimirK ε A) := by sorry
