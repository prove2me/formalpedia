-- Prove2me | Theorems.hex_a9.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_muCD_isHaar
-- name    : ReciprocityTheory.ChartRestriction.DS.muCD_isHaar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:46:24.649906+00:00
-- url     : https://prove2.me/theorems/a92a1646-83a3-4ee6-b3e6-c4139469889d
-- title:
--   DS: mu CD is Haar
-- statement:
--   The DS construction uses the mu CD is Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarMirror.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarMirror.lean#L36-L42

import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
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

theorem ReciprocityTheory.ChartRestriction.DS.muCD_isHaar (ε : Fin n → Bool) : (muCD ε).IsHaarMeasure := by sorry
