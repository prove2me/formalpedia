-- Prove2me | Theorems.hex_c6.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_cminor_cast
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.cminor_cast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:31:24.370146+00:00
-- url     : https://prove2.me/theorems/c678266c-17c5-52ed-9623-1782cc32b720
-- title:
--   Eval C: cminor cast
-- statement:
--   The Eval C construction uses the cminor cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L21-L23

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.cminor_cast {n p p' : ℕ} (h : p = p') (F : Fin n → Fin n → 𝒰) (R C : Fin p' → Fin n) (x : ℂ) :
    cminor F (R ∘ Fin.cast h) (C ∘ Fin.cast h) x = cminor F R C x := by sorry
