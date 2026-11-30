-- Prove2me | Theorems.hex_bc.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_hormander_hyp_d0af7a21f640
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_hormander_hyp_d0af7a21f640
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:37.891974+00:00
-- url     : https://prove2.me/theorems/bcd45ec4-4d89-4251-9b70-1e0ecf58c2d3
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS hormander hyp d0af7a21f640: P2 M Ground Theory Heights  Heights Effective HS hormander hyp d0af7a21f640
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS hormander hyp d0af7a21f640 construction uses the P2 M Ground Theory Heights  Heights Effective HS hormander hyp d0af7a21f640 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/Inhabitants.lean#L298-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/Inhabitants.lean#L298-L321

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Statements
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_hormander_hyp_d0af7a21f640 :
    IsAlgCover (flatAtlas 1) ∧
    (∀ j, (flatAtlas 1).SmoothOn ((flatAtlas 1).chart j).source (exPhiA.φ j)) ∧
    (∀ j k, ∀ x ∈ ((flatAtlas 1).chart j).source ∩ ((flatAtlas 1).chart k).source,
      exPhiA.φ j x = exPhiA.φ k x + Real.log (‖(trivLB (flatAtlas 1)).g j k x‖ ^ 2)) ∧
    (∀ j, ∀ y ∈ ((flatAtlas 1).chart j).target, ∀ w : Fin 1 → ℂ,
      0 ≤ levi (exPhiA.φ j ∘ ((flatAtlas 1).chart j).symm) y w) ∧
    (∀ j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (exOne j ∘ ((flatAtlas 1).chart j).symm)
      ((flatAtlas 1).chart j).target) ∧
    (∀ j k, ∀ x ∈ ((flatAtlas 1).chart j).source ∩ ((flatAtlas 1).chart k).source,
      exOne j x = jac (flatAtlas 1) j k x * (trivLB (flatAtlas 1)).g j k x * exOne k x) ∧
    (∀ j, ∀ x ∉ ((flatAtlas 1).chart j).source, exOne j x = 0) ∧
    (∀ j, ∀ y ∈ ((flatAtlas 1).chart j).target, ∀ ξ : Fin 1 → ℂ,
      ‖∑ l, dbarC (exOne j ∘ ((flatAtlas 1).chart j).symm) y l * starRingEnd ℂ (ξ l)‖ ^ 2 ≤
        (0 : ℝ) * levi (exPhiA.φ j ∘ ((flatAtlas 1).chart j).symm) y ξ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«hormander_hyp» := P2M_GroundTheory_Heights__Heights_EffectiveHS_hormander_hyp_d0af7a21f640
