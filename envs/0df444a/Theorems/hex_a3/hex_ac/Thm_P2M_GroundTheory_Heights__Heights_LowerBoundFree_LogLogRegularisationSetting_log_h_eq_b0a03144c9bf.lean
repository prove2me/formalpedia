-- Prove2me | Theorems.hex_a3.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_log_h_eq_b0a03144c9bf
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_log_h_eq_b0a03144c9bf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:45:52.313722+00:00
-- url     : https://prove2.me/theorems/a3ac4ecd-28bf-5780-abbd-38f56bbe4deb
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Setting log h eq b0a03144c9bf: P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Setting log h eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Setting log h eq b0a03144c9bf construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Setting log h eq b0a03144c9bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuSheetLeviNonneg.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuSheetLeviNonneg.lean#L53-L66

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
import Definitions.hex_ba.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRefAlongSheet
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_31.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuSheetLeviNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_log_h_eq_b0a03144c9bf {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)}
    {n : ℕ} {M : CxModel P n} {Xo : Set ((Σ k, ι k) → ℂ)} {A : HermLine ι} (S : LogLogRegularisationSetting M Xo A)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) (hY : M.proj z ∈ S.R.Yo) :
    Real.log (A.h z) = S.R.ph (M.proj z) + Real.log (S.ref.h z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LogLogRegularisationSetting».«log_h_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_log_h_eq_b0a03144c9bf
