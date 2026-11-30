-- Prove2me | Theorems.hex_92.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_sq_conj_diagonal
-- name    : ReciprocityTheory.ChartRestriction.DS.sq_conj_diagonal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:13:20.571241+00:00
-- url     : https://prove2.me/theorems/92eab850-b489-58ca-93d3-a2e2d534c9f2
-- title:
--   DS: sq conj diagonal
-- statement:
--   The DS construction uses the sq conj diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LeadingMinorConjDiagonal.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/LeadingMinorConjDiagonal.lean#L91-L97

import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ea.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LeadingMinorConjDiagonal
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

theorem ReciprocityTheory.ChartRestriction.DS.sq_conj_diagonal {m : ℕ} (V : Matrix (Fin m) (Fin m) ℂ) (ν : Fin m → ℂ) (hV : Vᴴ * V = 1) :
    V * diagonal ν * Vᴴ * (V * diagonal ν * Vᴴ) = V * diagonal (fun s => ν s ^ 2) * Vᴴ := by sorry
