-- Prove2me | Theorems.hex_67.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_cminor_reindex
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.cminor_reindex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:31:24.459427+00:00
-- url     : https://prove2.me/theorems/674858a3-77df-5d3f-8d51-55f562bc6dc4
-- title:
--   Eval C: cminor reindex
-- statement:
--   The Eval C construction uses the cminor reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L15-L19

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.cminor_reindex {n n' : ℕ} (F : Fin n → Fin n → 𝒰) (e : Fin n' → Fin n) (he : Function.Injective e)
    {p : ℕ} (R C : Fin p → Fin n') (x : ℂ) :
    cminor (fun a b => F (e a) (e b)) R C x = cminor F (e ∘ R) (e ∘ C) x := by sorry
