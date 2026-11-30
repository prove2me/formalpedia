-- Prove2me | Theorems.hex_ba.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_ph_nonneg
-- name    : ReciprocityTheory.ChartRestriction.DS.ph_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:27:44.422053+00:00
-- url     : https://prove2.me/theorems/ba851e71-fa40-5bb0-a257-07f9fb7201c4
-- title:
--   DS: ph nonneg
-- statement:
--   The DS construction uses the ph nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L54-L59

import Definitions.hex_1f.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FiPmatEqFiOneSmulPmat
import Definitions.hex_24.hex_af.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SCoefGeTwoOfHc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.ph_nonneg {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : Antitone lam) (z : PCoord ε → ℂ) :
    0 ≤ Ph lam (pmat z) := by sorry
