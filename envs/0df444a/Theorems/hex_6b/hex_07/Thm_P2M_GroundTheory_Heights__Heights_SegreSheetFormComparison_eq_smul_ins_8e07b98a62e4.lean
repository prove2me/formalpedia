-- Prove2me | Theorems.hex_6b.hex_07.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_eq_smul_ins_8e07b98a62e4
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_eq_smul_ins_8e07b98a62e4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:20:56.567937+00:00
-- url     : https://prove2.me/theorems/6b0714b9-05b4-434d-88c9-a2474e38076d
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison eq smul ins 8e07b98a62e4: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison eq smul ins 8e07b98a62e4
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison eq smul ins 8e07b98a62e4 construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison eq smul ins 8e07b98a62e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L135-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L135-L145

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

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_eq_smul_ins_8e07b98a62e4 (w : (Σ k, ι k) → ℂ) (hw : ∀ k, w ⟨k, jj k⟩ ≠ 0) :
    w = fun p => w ⟨p.1, jj p.1⟩ * ins jj (nrm jj w) p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«eq_smul_ins» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_eq_smul_ins_8e07b98a62e4
