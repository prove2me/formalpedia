-- Prove2me | Theorems.hex_53.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_eq_segre_chartLift_0299891c3712
-- name    : P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_eq_segre_chartLift_0299891c3712
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:26.793031+00:00
-- url     : https://prove2.me/theorems/53e5bfc7-b0dc-5822-97cf-786133b68ec8
-- title:
--   P2 M Ground Theory Heights  Heights Segre Chart Sheet Comparison eq segre chart Lift 0299891c3712: P2 M Ground Theory Heights  Heights Segre Chart Sheet Comparison eq segre chart Lift 0299891c3712
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Chart Sheet Comparison eq segre chart Lift 0299891c3712 construction uses the P2 M Ground Theory Heights  Heights Segre Chart Sheet Comparison eq segre chart Lift 0299891c3712 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreChartSheetCompare.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreChartSheetCompare.lean#L23-L39

import Mathlib
import Definitions.hex_3c.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartSheetCompare
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Definitions.hex_13.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartSheetCompare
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
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm pot segre)
open ComplexSets Matrix Filter Topology
open GroundTheory.Heights₂.Heights.SegreChartSheetComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_eq_segre_chartLift_0299891c3712 {P : Ideal (MRing ι)} {m : ℕ} {σ : Fin m ≃ ((k : K) → ι k)}
    {i : (k : K) → ι k} {J : Ideal (MvPolynomial (Fin m) ℂ)} (hJ : J ∈ segreChartComponents P σ i)
    {x : Fin m → ℂ} (hx : x ∈ zeroSet J) : x = fun a => segre (chartLift σ i x) (σ a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreChartSheetComparison».«eq_segre_chartLift» := P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_eq_segre_chartLift_0299891c3712
