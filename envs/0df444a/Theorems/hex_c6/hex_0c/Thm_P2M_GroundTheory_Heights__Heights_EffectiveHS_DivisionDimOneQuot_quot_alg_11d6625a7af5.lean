-- Prove2me | Theorems.hex_c6.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_alg_11d6625a7af5
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_alg_11d6625a7af5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:54:24.034657+00:00
-- url     : https://prove2.me/theorems/c60cf7de-6be8-5ee7-8b64-5f9db7dd2ef5
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot alg 11d6625a7af5: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot alg 11d6625a7af5
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot alg 11d6625a7af5 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot quot alg 11d6625a7af5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L113-L116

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_alg_11d6625a7af5 {a b g sk Fk : ℂ} (m : ℕ) (hg : g ≠ 0) (hsk : sk ≠ 0) :
    a * b * g ^ (1 + (m + 1)) * Fk / (g ^ 1 * sk) ^ m = a * b * g ^ (1 + 1) * (Fk / sk ^ m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«quot_alg» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_alg_11d6625a7af5
