-- Prove2me | Theorems.hex_bc.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_sum_gamma_nnMinus
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.sum_gamma_nnMinus
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:43:18.071766+00:00
-- url     : https://prove2.me/theorems/bc05ea2e-da10-5064-85da-afe03efd73b6
-- title:
--   Lap: sum gamma nn Minus
-- statement:
--   The Lap construction uses the sum gamma nn Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SumGammaNnMinus.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SumGammaNnMinus.lean#L13-L29

import Definitions.hex_4f.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPB
import Definitions.hex_5c.hex_c0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMF
import Definitions.hex_2a.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SumGammaNnMinus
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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.sum_gamma_nnMinus {M : Type*} [AddCommGroup M] [Module ℂ M] (m : ℕ)
    (E : Fin (m + 1) → Fin (m + 1) → Module.End ℂ M) (hE : IsGlRep E)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hQ : Q⁻¹ * Q = 1) (c₀ : ℂ) (j₀ : Fin (m + 1)) (om : ℂ) (v : M) :
    ∑ d, (c₀ * Q⁻¹ d j₀) • Capelli.nnMinus E (Q (Fin.last m)) om v d =
      (c₀ * (-1 : ℂ) ^ (m + (j₀ : ℕ))) •
        Capelli.cminor (frameE Q E) (Fin.last m).succAbove j₀.succAbove om v := by sorry
