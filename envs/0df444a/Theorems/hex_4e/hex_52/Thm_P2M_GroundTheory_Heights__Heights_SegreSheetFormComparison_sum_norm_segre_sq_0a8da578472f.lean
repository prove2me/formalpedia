-- Prove2me | Theorems.hex_4e.hex_52.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_norm_segre_sq_0a8da578472f
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_norm_segre_sq_0a8da578472f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:23.709653+00:00
-- url     : https://prove2.me/theorems/4e52b6c2-1fb7-55f2-920f-141f243e7119
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison sum norm segre sq 0a8da578472f: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison sum norm segre sq 0a8da578472f
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison sum norm segre sq 0a8da578472f construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison sum norm segre sq 0a8da578472f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L46-L49

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SegreSheetFormComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_norm_segre_sq_0a8da578472f [DecidableEq K] (w : (Σ k, ι k) → ℂ) :
    ∑ i', ‖segre w i'‖ ^ 2 = ∏ k, ∑ j, ‖w ⟨k, j⟩‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«sum_norm_segre_sq» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_norm_segre_sq_0a8da578472f
