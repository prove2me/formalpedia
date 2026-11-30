-- Prove2me | Theorems.hex_6f.hex_07.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_prod_segrePoly_update_aebb4ff30757
-- name    : P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_prod_segrePoly_update_aebb4ff30757
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:53.943325+00:00
-- url     : https://prove2.me/theorems/6f078755-3fbb-55a7-94d1-c4a73c8c4a46
-- title:
--   P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem prod segre Poly update aebb4ff30757: P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem prod segre Poly update aebb4ff30757
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem prod segre Poly update aebb4ff30757 construction uses the P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem prod segre Poly update aebb4ff30757 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L30-L39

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

theorem P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_prod_segrePoly_update_aebb4ff30757 (a b : (k : K) → ι k) :
    ∏ k, PtsSegreChart.segrePoly (Function.update a k (b k)) =
      PtsSegreChart.segrePoly b * PtsSegreChart.segrePoly a ^ (Fintype.card K - 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsChartDenNotMem».«prod_segrePoly_update» := P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_prod_segrePoly_update_aebb4ff30757
