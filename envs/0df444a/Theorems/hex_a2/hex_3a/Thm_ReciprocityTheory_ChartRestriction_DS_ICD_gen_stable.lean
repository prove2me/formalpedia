-- Prove2me | Theorems.hex_a2.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_gen_stable
-- name    : ReciprocityTheory.ChartRestriction.DS.ICD.gen_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:24:18.066764+00:00
-- url     : https://prove2.me/theorems/a23acc73-375f-5bf2-9d4b-21941670749c
-- title:
--   ICD: gen stable
-- statement:
--   The ICD construction uses the gen stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/InfCharDataA.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/InfCharDataA.lean#L27-L29

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.ICD
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.ICD.gen_stable {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {x : M} (hx : x ∈ genSub E V)
    (a b : Fin n) : E a b x ∈ genSub E V := by sorry
