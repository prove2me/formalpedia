-- Prove2me | Theorems.hex_b1.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartSectionNotMem_coneMap_of_isMultiHomog_ebe03be0054c
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ChartSectionNotMem_coneMap_of_isMultiHomog_ebe03be0054c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T16:28:21.933775+00:00
-- url     : https://prove2.me/theorems/b11f7c2a-00e5-43d3-9fac-8cbad12564b8
-- title:
--   P2 M Ground Theory Heights  Heights Targets Chart Section Not Mem cone Map of is Multi Homog ebe03be0054c: P2 M Ground Theory Heights  Heights Targets Chart Section Not Mem cone Map of is Multi Homog
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Chart Section Not Mem cone Map of is Multi Homog ebe03be0054c construction uses the P2 M Ground Theory Heights  Heights Targets Chart Section Not Mem cone Map of is Multi Homog ebe03be0054c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSectionNotMem.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartSectionNotMem.lean#L41-L48

import Mathlib
import Definitions.hex_53.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSection
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_92.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSectionNotMem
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Algebra
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar IsSectionOn mcPts segre)
open GroundTheory.Heights₂.Heights.Targets.ChartSectionNotMem
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_ChartSectionNotMem_coneMap_of_isMultiHomog_ebe03be0054c (𝔮 : Ideal (MvPolynomial (Σ k, ι k) ℂ)) {f : MvPolynomial (Σ k, ι k) ℂ}
    {a : K → ℕ} (hf : ReciprocityTheory.AnForm.R.IsMultiHomog f a) :
    coneMap 𝔮 f = (∏ k, X k ^ a k) * C (Ideal.Quotient.mk 𝔮 f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ChartSectionNotMem».«coneMap_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_Targets_ChartSectionNotMem_coneMap_of_isMultiHomog_ebe03be0054c
