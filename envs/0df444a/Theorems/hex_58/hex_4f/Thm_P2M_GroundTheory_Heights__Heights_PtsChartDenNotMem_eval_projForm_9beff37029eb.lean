-- Prove2me | Theorems.hex_58.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_eval_projForm_9beff37029eb
-- name    : P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_eval_projForm_9beff37029eb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:53.999647+00:00
-- url     : https://prove2.me/theorems/584f940a-9237-52c1-ab04-f64eb2b40424
-- title:
--   P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem eval proj Form 9beff37029eb: P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem eval proj Form 9beff37029eb
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem eval proj Form 9beff37029eb construction uses the P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem eval proj Form 9beff37029eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L52-L58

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

theorem P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_eval_projForm_9beff37029eb {e : ℕ} (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (r : Fin (e + 1))
    (w : ((k : K) → ι k) → ℂ) : eval w (projForm Ψ r) = Ψ w r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsChartDenNotMem».«eval_projForm» := P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_eval_projForm_9beff37029eb
