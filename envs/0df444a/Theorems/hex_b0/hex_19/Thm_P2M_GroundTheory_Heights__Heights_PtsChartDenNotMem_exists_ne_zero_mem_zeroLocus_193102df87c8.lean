-- Prove2me | Theorems.hex_b0.hex_19.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_ne_zero_mem_zeroLocus_193102df87c8
-- name    : P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_ne_zero_mem_zeroLocus_193102df87c8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:56.755056+00:00
-- url     : https://prove2.me/theorems/b019fb15-f6aa-50ed-a4e9-edfed18c0936
-- title:
--   P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem exists ne zero mem zero Locus 193102df87c8: P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem exists ne zero mem zero Locus 193102df87
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem exists ne zero mem zero Locus 193102df87c8 construction uses the P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem exists ne zero mem zero Locus 193102df87c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L263-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L263-L288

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

theorem P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_ne_zero_mem_zeroLocus_193102df87c8 {σ : Type} [Fintype σ] (W : Ideal (MvPolynomial σ ℂ)) [W.IsPrime]
    (hW : (1 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℂ ⧸ W)) :
    ∃ w ∈ zeroLocus ℂ W, w ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsChartDenNotMem».«exists_ne_zero_mem_zeroLocus» := P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_ne_zero_mem_zeroLocus_193102df87c8
