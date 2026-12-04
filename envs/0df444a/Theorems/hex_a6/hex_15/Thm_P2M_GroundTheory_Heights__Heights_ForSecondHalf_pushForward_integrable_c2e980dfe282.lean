-- Prove2me | Theorems.hex_a6.hex_15.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_pushForward_integrable_c2e980dfe282
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_pushForward_integrable_c2e980dfe282
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:41.592478+00:00
-- url     : https://prove2.me/theorems/a6159948-50fc-5507-8213-26179d0b0cbd
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half push Forward integrable c2e980dfe282: P2 M Ground Theory Heights  Heights For Second Half push Forward integrable c2e980dfe282
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half push Forward integrable c2e980dfe282 construction uses the P2 M Ground Theory Heights  Heights For Second Half push Forward integrable c2e980dfe282 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PtsIntegrable.lean#L15-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PtsIntegrable.lean#L15-L70

import Mathlib
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
import Definitions.hex_d7.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PtsIntegrable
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_pushForward_integrable_c2e980dfe282 [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (q : X → Fin e → ℂ) (S : Set X)
    (hS : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S) = 0)
    (hq : ∀ x ∉ S, ∀ j, x ∈ (A.chart j).source →
      AnalyticAt ℂ (q ∘ (A.chart j).symm) (A.chart j x) ∧
        LinearMap.det (fderiv ℂ (q ∘ (A.chart j).symm) (A.chart j x) :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0)
    (hfin : ∀ y, (q ⁻¹' {y} \ S).Finite) (g : X → ℝ) (hg : MIntegrable A Φ g) :
    Integrable (fun y => ∑ᶠ x ∈ q ⁻¹' {y} \ S, g x * pushDens A Φ q x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«pushForward_integrable» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_pushForward_integrable_c2e980dfe282
