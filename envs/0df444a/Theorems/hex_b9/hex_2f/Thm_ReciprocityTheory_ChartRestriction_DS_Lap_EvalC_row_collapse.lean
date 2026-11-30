-- Prove2me | Theorems.hex_b9.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_row_collapse
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.row_collapse
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:30:03.269289+00:00
-- url     : https://prove2.me/theorems/b92f5813-ee1b-5e27-a181-b4a0d8218c9c
-- title:
--   Eval C: row collapse
-- statement:
--   The Eval C construction uses the row collapse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMC.lean#L169-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMC.lean#L169-L186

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.row_collapse (E : Fin n → Fin n → 𝒰) {p : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (R τ : Fin p → Fin n)
    (x : ℂ) :
    ((p.factorial : ℕ) : ℂ) • ∑ ι : Fin p → Fin n, (A.submatrix R ι).det • prodIT E x ι τ =
      ∑ ρ : Fin p → Fin n, (A.submatrix R ρ).det • cminor E ρ τ x := by sorry
