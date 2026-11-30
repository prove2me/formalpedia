-- Prove2me | Theorems.hex_84.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_fm_sum_ite_left
-- name    : ReciprocityTheory.ChartRestriction.DS.fm_sum_ite_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T17:03:50.228788+00:00
-- url     : https://prove2.me/theorems/84736cd8-234a-53ba-8526-e115dc9f1655
-- title:
--   DS: fm sum ite left
-- statement:
--   The DS construction uses the fm sum ite left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/FmFormBAddLeft.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/FmFormBAddLeft.lean#L23-L25

import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_11.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FmFormBAddLeft
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.fm_sum_ite_left (w : Fin n → ℂ) (a : Fin n) (x : D) (G : Fin n → D) :
    ∑ c, w c * inner ℂ (((if c = a then x else 0 : D)) : H) ((G c : D) : H) = w a * inner ℂ (x : H) ((G a : D) : H) := by sorry
