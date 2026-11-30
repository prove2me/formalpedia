-- Prove2me | Theorems.hex_b1.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_chart_97af3de256a4
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_chart_97af3de256a4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:07.059645+00:00
-- url     : https://prove2.me/theorems/b14c2ebe-753a-5bed-bde5-2592d5189f36
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot continuous At of chart 97af3de256a4: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot continuous At of char
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot continuous At of chart 97af3de256a4 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot continuous At of chart 97af3de256a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L56-L63

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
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
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_chart_97af3de256a4 (A : FinHolAtlas 1 U) {f : U → ℂ} {c : Fin A.n} {x : U}
    (hx : x ∈ (A.chart c).source) (h : ContinuousAt (f ∘ (A.chart c).symm) (A.chart c x)) :
    ContinuousAt f x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«continuousAt_of_chart» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_chart_97af3de256a4
