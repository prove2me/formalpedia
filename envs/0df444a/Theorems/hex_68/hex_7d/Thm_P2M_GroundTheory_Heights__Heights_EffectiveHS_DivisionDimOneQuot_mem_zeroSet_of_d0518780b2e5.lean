-- Prove2me | Theorems.hex_68.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_mem_zeroSet_of_d0518780b2e5
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_mem_zeroSet_of_d0518780b2e5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:08.31182+00:00
-- url     : https://prove2.me/theorems/687d2728-a4fe-52d8-a474-1af6757b603a
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot mem zero Set of d0518780b2e5: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot mem zero Set of d0518780b2e5
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot mem zero Set of d0518780b2e5 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot mem zero Set of d0518780b2e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L93-L101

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_mem_zeroSet_of_d0518780b2e5 {j : Fin X.A.n} {x : X.U} (hxj : x ∈ (X.A.chart j).source)
    (h : Z.s 0 j x = 0) : x ∈ zeroSet X.A Z.s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«mem_zeroSet_of» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_mem_zeroSet_of_d0518780b2e5
