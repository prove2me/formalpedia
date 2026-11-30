-- Prove2me | Theorems.hex_d1.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_FSG_lower_9a46291c5020
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_FSG_lower_9a46291c5020
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:50.471251+00:00
-- url     : https://prove2.me/theorems/d13c7f54-7f09-51d6-920b-23af340d7252
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C FSG lower 9a46291c5020: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C FSG lower 9a46291c5020
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C FSG lower 9a46291c5020 construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison hess C FSG lower 9a46291c5020 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L248-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L248-L301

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
variable (jj : (k : K) → ι k)
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_FSG_lower_9a46291c5020 (t : Fin (NN ι) → ℂ) (ht : ‖t‖ ≤ 1) :
    ((((2 * (1 + NN ι : ℝ) ^ 2 : ℝ)) : ℂ) • hessC (FSG ι) t - 1).PosSemidef := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«hessC_FSG_lower» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_FSG_lower_9a46291c5020
