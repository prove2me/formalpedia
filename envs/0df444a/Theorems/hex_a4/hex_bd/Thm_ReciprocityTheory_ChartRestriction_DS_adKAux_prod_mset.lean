-- Prove2me | Theorems.hex_a4.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_adKAux_prod_mset
-- name    : ReciprocityTheory.ChartRestriction.DS.adKAux_prod_mset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:57:30.546536+00:00
-- url     : https://prove2.me/theorems/a4bdf1c3-e1aa-5d8e-bb22-d138a04daa12
-- title:
--   DS: ad KAux prod mset
-- statement:
--   The DS construction uses the ad KAux prod mset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/AdKMeasurePreserving.lean#L143-L145

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem ReciprocityTheory.ChartRestriction.DS.adKAux_prod_mset (x : Fin n → ℝ) : ∏ a, ∏ b, shc (x a - x b) =
    ((univ.val.map x).map fun u => ((univ.val.map x).map fun v => shc (u - v)).prod).prod := by sorry
