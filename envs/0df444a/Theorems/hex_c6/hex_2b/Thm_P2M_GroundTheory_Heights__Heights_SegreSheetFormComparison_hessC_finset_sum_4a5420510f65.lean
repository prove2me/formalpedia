-- Prove2me | Theorems.hex_c6.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_finset_sum_4a5420510f65
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_finset_sum_4a5420510f65
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:49.706978+00:00
-- url     : https://prove2.me/theorems/c62be598-2baf-5dac-9b2b-d6a9296ea27b
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C finset sum 4a5420510f65: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C finset sum 4a5420510f65
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C finset sum 4a5420510f65 construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C finset sum 4a5420510f65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L17-L29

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

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_finset_sum_4a5420510f65 {D : ℕ} {α : Type*} (s : Finset α) (f : α → (Fin D → ℂ) → ℝ) (z : Fin D → ℂ)
    (hf : ∀ a ∈ s, ContDiffAt ℝ 2 (f a) z) :
    hessC (fun w => ∑ a ∈ s, f a w) z = ∑ a ∈ s, hessC (f a) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«hessC_finset_sum» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_finset_sum_4a5420510f65
