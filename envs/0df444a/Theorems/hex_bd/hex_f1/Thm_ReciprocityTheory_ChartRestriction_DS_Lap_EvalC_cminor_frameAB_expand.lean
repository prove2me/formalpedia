-- Prove2me | Theorems.hex_bd.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_cminor_frameAB_expand
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.cminor_frameAB_expand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:30:11.644185+00:00
-- url     : https://prove2.me/theorems/bdf11f3e-237c-5599-bcad-da5a047a7d2d
-- title:
--   Eval C: cminor frame AB expand
-- statement:
--   The Eval C construction uses the cminor frame AB expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMC.lean#L135-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMC.lean#L135-L161

import Definitions.hex_e5.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_ColAnti
import Definitions.hex_4b.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HaarRightStatement
import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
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
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰] {n : ℕ}
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰] {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.cminor_frameAB_expand (A B : Matrix (Fin n) (Fin n) ℂ) (hAB : A * B = 1) (E : Fin n → Fin n → 𝒰)
    {p : ℕ} (R C : Fin p → Fin n) (x : ℂ) :
    cminor (frameAB A B E) R C x = ∑ ι : Fin p → Fin n, ∑ τ : Fin p → Fin n,
      ((A.submatrix R ι).det * ∏ j, B (τ j) (C j)) • prodIT E x ι τ := by sorry
