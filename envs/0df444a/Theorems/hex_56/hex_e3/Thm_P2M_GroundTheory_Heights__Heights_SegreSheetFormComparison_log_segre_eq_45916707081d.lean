-- Prove2me | Theorems.hex_56.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_segre_eq_45916707081d
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_segre_eq_45916707081d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:53.393073+00:00
-- url     : https://prove2.me/theorems/56e3cfef-153f-5d8c-9307-64c637c5fd65
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison log segre eq 45916707081d: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison log segre eq 45916707081d
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison log segre eq 45916707081d construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison log segre eq 45916707081d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L168-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L168-L190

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

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_segre_eq_45916707081d (w : (Σ k, ι k) → ℂ) (hw : ∀ k, w ⟨k, jj k⟩ ≠ 0) :
    Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2)) =
      FSG ι (nrm jj w) + ∑ k, (1 : ℝ) * Real.log ‖w ⟨k, jj k⟩‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«log_segre_eq» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_segre_eq_45916707081d
