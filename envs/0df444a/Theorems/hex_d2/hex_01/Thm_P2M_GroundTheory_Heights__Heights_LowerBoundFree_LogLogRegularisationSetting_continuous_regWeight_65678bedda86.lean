-- Prove2me | Theorems.hex_d2.hex_01.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_continuous_regWeight_65678bedda86
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_continuous_regWeight_65678bedda86
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:42.335914+00:00
-- url     : https://prove2.me/theorems/d201acb5-c728-53ca-9f8c-b2261ed8d905
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Setting continuous reg Weight 65678bedda86: P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Sett
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Setting continuous reg Weight 65678bedda86 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Log Log Regularisation Setting continuous reg Weight 65678bedda86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLimits.lean#L186-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLimits.lean#L186-L197

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_8a.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsCompactImageClosureMid
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Theorems.hex_b3.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Regular_continuous_of_atlasSmooth_9b3e9dc0f791
import Theorems.hex_7a.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Regular_regMax_bounds_7e37d99f8d7b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (Mollifier tmax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.Regular (BoundedPshData RegChartData PotentialCharts regMax_bounds
  continuous_of_atlasSmooth)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d} {Xo : Set ((Σ k, ι k) → ℂ)}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_continuous_regWeight_65678bedda86 {A : HermLine ι} (S : LogLogRegularisationSetting M Xo A) (hS : S.IsTied) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (S.regWeight t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LogLogRegularisationSetting».«continuous_regWeight» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_continuous_regWeight_65678bedda86
