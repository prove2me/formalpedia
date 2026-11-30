-- Prove2me | Theorems.hex_c1.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_h_smul_b1a5ff8b8cfa
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_h_smul_b1a5ff8b8cfa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:51.824116+00:00
-- url     : https://prove2.me/theorems/c1e071b0-0f30-5a24-a06b-3350bfb44dfa
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison log h smul b1a5ff8b8cfa: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison log h smul b1a5ff8b8cfa
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison log h smul b1a5ff8b8cfa construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison log h smul b1a5ff8b8cfa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L53-L59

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
omit [DecidableEq K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_h_smul_b1a5ff8b8cfa (A : HermLine ι) (c : K → ℂ) (w : (Σ k, ι k) → ℂ) (hc : ∀ k, c k ≠ 0)
    (hw : ∀ k, ∃ j, w ⟨k, j⟩ ≠ 0) :
    Real.log (A.h (fun p => c p.1 * w p)) = Real.log (A.h w) + ∑ k, (A.a k : ℝ) * Real.log ‖c k‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«log_h_smul» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_h_smul_b1a5ff8b8cfa
