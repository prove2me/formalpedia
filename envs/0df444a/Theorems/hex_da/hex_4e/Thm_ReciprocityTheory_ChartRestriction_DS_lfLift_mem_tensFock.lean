-- Prove2me | Theorems.hex_da.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_mem_tensFock
-- name    : ReciprocityTheory.ChartRestriction.DS.lfLift_mem_tensFock
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T09:56:21.772894+00:00
-- url     : https://prove2.me/theorems/da4e838c-6c56-58b8-bf16-17e639d1c259
-- title:
--   DS: lf Lift mem tens Fock
-- statement:
--   The DS construction uses the lf Lift mem tens Fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/LowFockE.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/LowFockE.lean#L40-L44

import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_a8.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockE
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {N : Type*} [AddCommGroup N] [Module ℂ N]

theorem ReciprocityTheory.ChartRestriction.DS.lfLift_mem_tensFock (ε : Fin n → Bool) {V : Submodule ℂ N} {x : LfIdx ε → N} (hx : ∀ S, x S ∈ V) :
    lfLift ε x ∈ tensFock (n := n) V := by sorry
