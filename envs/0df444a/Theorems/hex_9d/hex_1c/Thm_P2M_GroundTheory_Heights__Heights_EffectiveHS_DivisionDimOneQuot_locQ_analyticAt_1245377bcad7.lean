-- Prove2me | Theorems.hex_9d.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_analyticAt_1245377bcad7
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_analyticAt_1245377bcad7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:30.936228+00:00
-- url     : https://prove2.me/theorems/9d1c0e43-b077-5731-895b-803ae2b6c46c
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot loc Q analytic At 1245377bcad7: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot loc Q analytic At 1245377b
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot loc Q analytic At 1245377bcad7 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot loc Q analytic At 1245377bcad7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L208-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L208-L219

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
variable {X : EmbDatum 1} (Z : ZeroDatum X)

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_analyticAt_1245377bcad7 (Q : ℂ → ℂ) (j c i : Fin X.A.n) {y : Fin 1 → ℂ}
    (hy : y ∈ (X.A.chart i).target) (hj : (X.A.chart i).symm y ∈ (X.A.chart j).source)
    (hc : (X.A.chart i).symm y ∈ (X.A.chart c).source)
    (hQ : AnalyticAt ℂ Q (coordFin1 (X.A.chart c ((X.A.chart i).symm y)))) :
    AnalyticAt ℂ (locQ X Q j c ∘ (X.A.chart i).symm) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«locQ_analyticAt» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_analyticAt_1245377bcad7
