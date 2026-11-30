-- Prove2me | Theorems.hex_91.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_segreConeMap_projForm_6d5daeba56e1
-- name    : P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_segreConeMap_projForm_6d5daeba56e1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:59.892166+00:00
-- url     : https://prove2.me/theorems/918ab2fe-993b-5c17-b8b2-2d9f49285ffb
-- title:
--   P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem segre Cone Map proj Form 6d5daeba56e1: P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem segre Cone Map proj Form 6d5daeba56e1
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem segre Cone Map proj Form 6d5daeba56e1 construction uses the P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem segre Cone Map proj Form 6d5daeba56e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L60-L70

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsChartDenNotMem
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_segreConeMap_projForm_6d5daeba56e1 (J : Ideal (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ)) {e : ℕ}
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (r : Fin (e + 1)) :
    segreConeMap J (projForm Ψ r) = X () * C (Ideal.Quotient.mk J (PtsSegreChart.projPoly Ψ r)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsChartDenNotMem».«segreConeMap_projForm» := P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_segreConeMap_projForm_6d5daeba56e1
