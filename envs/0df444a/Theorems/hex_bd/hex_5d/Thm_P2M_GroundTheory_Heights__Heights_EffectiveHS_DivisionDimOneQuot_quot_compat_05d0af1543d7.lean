-- Prove2me | Theorems.hex_bd.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_compat_05d0af1543d7
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_compat_05d0af1543d7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:54:28.420133+00:00
-- url     : https://prove2.me/theorems/bd5d1f40-1b5d-500b-8aa4-e7c1b022e800
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot compat 05d0af1543d7: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot compat 05d0af1543d7
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot compat 05d0af1543d7 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot compat 05d0af1543d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L307-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L307-L354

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_compat_05d0af1543d7 {m : ℕ} {F : Fin X.A.n → X.U → ℂ}
    (hF : F ∈ topSections X.A X.L₂ X.L (1 + (m + 1))) (hfil : IsFil X.A Z.s F m)
    (j k : Fin X.A.n) (x : X.U) (hx : x ∈ (X.A.chart j).source ∩ (X.A.chart k).source) :
    quot X (Z.s 0) F m j x =
      jac X.A j k x * X.L₂.g j k x * X.L.g j k x ^ (1 + 1) * quot X (Z.s 0) F m k x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«quot_compat» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_compat_05d0af1543d7
