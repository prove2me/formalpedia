-- Prove2me | Theorems.hex_59.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_gen_stable_frame
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.gen_stable_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:41:54.446738+00:00
-- url     : https://prove2.me/theorems/59e39c4d-f308-5740-87e3-89d06219821a
-- title:
--   Capelli Minor Restriction: gen stable frame
-- statement:
--   The Capelli Minor Restriction construction uses the gen stable frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalPB.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalPB.lean#L25-L32

import Definitions.hex_33.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPA
import Definitions.hex_29.hex_f4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ListProdMemOfForall
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
import Definitions.hex_4f.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.gen_stable_frame {n : ℕ} (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M)
    (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) {v : M} (hv : v ∈ genSub E V) :
    frameE Q E i j v ∈ genSub E V := by sorry
