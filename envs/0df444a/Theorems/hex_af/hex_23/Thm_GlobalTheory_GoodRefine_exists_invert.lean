-- Prove2me | Theorems.hex_af.hex_23.Thm_GlobalTheory_GoodRefine_exists_invert
-- name    : GlobalTheory.GoodRefine.exists_invert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:00:47.794417+00:00
-- url     : https://prove2.me/theorems/af23afd4-2489-591c-8105-2613e4ccdd8b
-- title:
--   Good Refine: exists invert
-- statement:
--   The Good Refine construction uses the exists invert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRefinedFlagChartIntegralPointsInOpen.lean#L107-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRefinedFlagChartIntegralPointsInOpen.lean#L107-L139

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_67.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AdjoinRatiosOfSpanEqTop
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRefinedFlagChartIntegralPointsInOpen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg GlobalTheory.GoodPts GlobalTheory.GoodTransfer
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.GoodRefine

theorem GlobalTheory.GoodRefine.exists_invert {K Ω L V : Type} [Field K] [Field Ω] [Field L] [Algebra K Ω] [Algebra K L] [CommRing V]
    [IsDomain V] [ValuationRing V] [Algebra V L] [IsFractionRing V L] (R : Subalgebra K Ω) (g : R) (ψ : R →ₐ[K] L)
    (hg : ψ g ≠ 0) :
    ∃ (R₀ : Subalgebra K Ω) (hle : R ≤ R₀) (ψ₀ : R₀ →ₐ[K] L) (h : R₀), (g : Ω) ≠ 0 ∧ (g : Ω)⁻¹ ∈ R₀ ∧
      (Algebra.Smooth K R → Algebra.Smooth K R₀) ∧ ψ₀.comp (Subalgebra.inclusion hle) = ψ ∧ (h : Ω) ≠ 0 ∧
      (h : Ω)⁻¹ ∈ R₀ ∧ ψ₀ h ∈ (algebraMap V L).range ∧
      ∀ R' : Subalgebra K Ω, R ≤ R' → (h : Ω) ∈ R' → (h : Ω)⁻¹ ∈ R' → R₀ ≤ R' := by sorry
