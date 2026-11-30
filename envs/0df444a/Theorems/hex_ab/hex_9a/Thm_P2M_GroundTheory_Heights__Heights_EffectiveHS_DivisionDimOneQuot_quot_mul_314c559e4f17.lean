-- Prove2me | Theorems.hex_ab.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_mul_314c559e4f17
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_mul_314c559e4f17
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:54:21.409744+00:00
-- url     : https://prove2.me/theorems/ab9a7558-71ed-4a3c-b833-2d577f06920f
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot mul 314c559e4f17: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot mul 314c559e4f17
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot mul 314c559e4f17 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot mul 314c559e4f17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L356-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L356-L376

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_mul_314c559e4f17 {m : ℕ} {F : Fin X.A.n → X.U → ℂ}
    (hF : F ∈ topSections X.A X.L₂ X.L (1 + (m + 1))) (hfil : IsFil X.A Z.s F m)
    (j : Fin X.A.n) (x : X.U) : F j x = Z.s 0 j x ^ m * quot X (Z.s 0) F m j x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«quot_mul» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_mul_314c559e4f17
