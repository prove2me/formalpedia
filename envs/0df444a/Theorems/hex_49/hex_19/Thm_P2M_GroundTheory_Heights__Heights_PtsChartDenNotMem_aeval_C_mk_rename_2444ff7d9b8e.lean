-- Prove2me | Theorems.hex_49.hex_19.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_aeval_C_mk_rename_2444ff7d9b8e
-- name    : P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_aeval_C_mk_rename_2444ff7d9b8e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:56.794+00:00
-- url     : https://prove2.me/theorems/4919c5f1-eca7-5125-9605-7862e832b799
-- title:
--   P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem aeval C mk rename 2444ff7d9b8e: P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem aeval C mk rename 2444ff7d9b8e
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem aeval C mk rename 2444ff7d9b8e construction uses the P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem aeval C mk rename 2444ff7d9b8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L74-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L74-L88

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
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_aeval_C_mk_rename_2444ff7d9b8e (J : Ideal (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ))
    (f : MvPolynomial (Σ k, ι k) ℂ) :
    aeval (fun q => (C (Ideal.Quotient.mk J (X (PtsSegreChart.coordEquiv q))) :
      MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J))) f =
      C (Ideal.Quotient.mk J (rename PtsSegreChart.coordEquiv f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsChartDenNotMem».«aeval_C_mk_rename» := P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_aeval_C_mk_rename_2444ff7d9b8e
