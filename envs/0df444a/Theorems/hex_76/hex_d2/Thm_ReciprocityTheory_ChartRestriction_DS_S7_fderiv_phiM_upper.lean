-- Prove2me | Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_S7_fderiv_phiM_upper
-- name    : ReciprocityTheory.ChartRestriction.DS.S7.fderiv_phiM_upper
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T09:44:55.645862+00:00
-- url     : https://prove2.me/theorems/76d2e0b5-bb6a-4dd6-9fbd-cd693ed758fb
-- title:
--   S7: fderiv phi M upper
-- statement:
--   The S7 construction uses the fderiv phi M upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/PhiPart.lean#L220-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/PhiPart.lean#L220-L228

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_40.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiCas
import Definitions.hex_8d.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.S7.fderiv_phiM_upper (μ : Fin n → ℤ) {z X : Matrix (Fin n) (Fin n) ℂ} (hz : z ∈ OmegaSet n)
    (hX : IsUpperTri X) :
    fderiv ℂ (PhiM μ) z (z * X) = -(∑ a, (μ a : ℂ) * X a a) * PhiM μ z := by sorry
