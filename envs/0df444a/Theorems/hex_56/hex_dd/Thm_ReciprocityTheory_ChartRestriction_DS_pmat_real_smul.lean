-- Prove2me | Theorems.hex_56.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_pmat_real_smul
-- name    : ReciprocityTheory.ChartRestriction.DS.pmat_real_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:30.183717+00:00
-- url     : https://prove2.me/theorems/56dd306a-4502-5d6c-ab56-5577e9573ca6
-- title:
--   DS: pmat real smul
-- statement:
--   The DS construction uses the pmat real smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PBridge.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PBridge.lean#L24-L26

import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_70.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PBridge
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

theorem ReciprocityTheory.ChartRestriction.DS.pmat_real_smul {ε : Fin n → Bool} (t : ℝ) (z : PCoord ε → ℂ) :
    pmat ((t : ℂ) • z) = (t : ℂ) • pmat z := by sorry
