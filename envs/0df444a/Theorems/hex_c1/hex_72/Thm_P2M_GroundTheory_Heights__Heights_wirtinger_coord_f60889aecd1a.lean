-- Prove2me | Theorems.hex_c1.hex_72.Thm_P2M_GroundTheory_Heights__Heights_wirtinger_coord_f60889aecd1a
-- name    : P2M_GroundTheory_Heights__Heights_wirtinger_coord_f60889aecd1a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:24.925691+00:00
-- url     : https://prove2.me/theorems/c172ff60-db52-4559-ad30-1171bd21c0bb
-- title:
--   P2 M Ground Theory Heights  Heights wirtinger coord f60889aecd1a: P2 M Ground Theory Heights  Heights wirtinger coord f60889aecd1a
-- statement:
--   The P2 M Ground Theory Heights  Heights wirtinger coord f60889aecd1a construction uses the P2 M Ground Theory Heights  Heights wirtinger coord f60889aecd1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L24-L29

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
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
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_wirtinger_coord_f60889aecd1a (j k : Fin N) (z : Fin N → ℂ) :
    wirtinger (fun w => w k) j z = if j = k then 1 else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«wirtinger_coord» := P2M_GroundTheory_Heights__Heights_wirtinger_coord_f60889aecd1a
