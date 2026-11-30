-- Prove2me | Theorems.hex_54.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_gap_lamT
-- name    : ReciprocityTheory.ChartRestriction.DS.gap_lamT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:03:56.102779+00:00
-- url     : https://prove2.me/theorems/54aa4d2b-cd32-5f01-acac-d1fb46fdeb13
-- title:
--   DS: gap lam T
-- statement:
--   The DS construction uses the gap lam T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ProdSubLtEqFactorial.lean#L66-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ProdSubLtEqFactorial.lean#L66-L81

import Definitions.hex_8e.hex_de.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdDefs
import Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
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

theorem ReciprocityTheory.ChartRestriction.DS.gap_lamT {ε : Fin n → Bool} {lam : Fin n → ℝ} {h : ℝ} (hlam : StrictAnti lam)
    (hgap : GapAtLeast ε lam h) (t : ℕ) : GapAtLeast ε (lamT lam t) (h + t) := by sorry
