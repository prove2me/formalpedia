-- Prove2me | Theorems.hex_ab.hex_93.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_blochVector_apply_0315f63c3f22
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_blochVector_apply_0315f63c3f22
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:25.18081+00:00
-- url     : https://prove2.me/theorems/ab9391f1-8fc2-4437-85b6-2ee127d3e655
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles bloch Vector apply 0315f63c3f22: P2 M Ground Theory Heights  Heights Flag Bundles bloch Vector apply 0315f63c3f22
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles bloch Vector apply 0315f63c3f22 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles bloch Vector apply 0315f63c3f22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBlochOverlap.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PBlochOverlap.lean#L9-L15

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_e9.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBlochOverlap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped InnerProductSpace ComplexConjugate Matrix

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_blochVector_apply_0315f63c3f22 (e : EuclideanSpace ℂ (Fin 2)) :
    blochVector e 0 = 2 * ((e 0).re * (e 1).re + (e 0).im * (e 1).im) ∧
    blochVector e 1 = 2 * ((e 0).re * (e 1).im - (e 0).im * (e 1).re) ∧
    blochVector e 2 = (e 0).re ^ 2 + (e 0).im ^ 2 - (e 1).re ^ 2 - (e 1).im ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«blochVector_apply» := P2M_GroundTheory_Heights__Heights_FlagBundles_blochVector_apply_0315f63c3f22
