-- Prove2me | Theorems.hex_c8.hex_07.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_mem_mcPts_update_bfb447af2f14
-- name    : P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_mem_mcPts_update_bfb447af2f14
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:45.760336+00:00
-- url     : https://prove2.me/theorems/c807a313-4982-5ef7-8d18-84ee20d70c74
-- title:
--   P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem mem mc Pts update bfb447af2f14: P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem mem mc Pts update bfb447af2f14
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem mem mc Pts update bfb447af2f14 construction uses the P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem mem mc Pts update bfb447af2f14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L290-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L290-L329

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

theorem P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_mem_mcPts_update_bfb447af2f14 (P : Ideal (MRing ι)) (hP : IsMultiHomogIdeal P)
    (J : Ideal (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ))
    (hJP : ∀ f ∈ P, rename PtsSegreChart.coordEquiv (map (Int.castRingHom ℂ) f) ∈ J)
    (w : ((k : K) → ι k) → ℂ) (hw : ∀ f ∈ RingHom.ker (segreConeMap J), eval w f = 0)
    (a : (k : K) → ι k) (ha : w a ≠ 0) :
    (fun q : Σ k, ι k => w (Function.update a q.1 q.2)) ∈ mcPts P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsChartDenNotMem».«mem_mcPts_update» := P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_mem_mcPts_update_bfb447af2f14
