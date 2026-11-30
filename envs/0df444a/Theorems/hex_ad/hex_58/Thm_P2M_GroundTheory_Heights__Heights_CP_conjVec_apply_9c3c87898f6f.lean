-- Prove2me | Theorems.hex_ad.hex_58.Thm_P2M_GroundTheory_Heights__Heights_CP_conjVec_apply_9c3c87898f6f
-- name    : P2M_GroundTheory_Heights__Heights_CP_conjVec_apply_9c3c87898f6f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:36.666833+00:00
-- url     : https://prove2.me/theorems/ad58ac71-29b9-433c-b527-7fee19602447
-- title:
--   P2 M Ground Theory Heights  Heights CP conj Vec apply 9c3c87898f6f: P2 M Ground Theory Heights  Heights CP conj Vec apply 9c3c87898f6f
-- statement:
--   The P2 M Ground Theory Heights  Heights CP conj Vec apply 9c3c87898f6f construction uses the P2 M Ground Theory Heights  Heights CP conj Vec apply 9c3c87898f6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L24-L25

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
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
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_conjVec_apply_9c3c87898f6f (w : Fin (N + 1) → ℂ) (k : Fin (N + 1)) :
    conjVec w k = starRingEnd ℂ (w k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«conjVec_apply» := P2M_GroundTheory_Heights__Heights_CP_conjVec_apply_9c3c87898f6f
