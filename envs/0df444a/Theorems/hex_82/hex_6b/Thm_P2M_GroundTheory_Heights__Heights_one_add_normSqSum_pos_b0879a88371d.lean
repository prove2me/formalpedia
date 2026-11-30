-- Prove2me | Theorems.hex_82.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d
-- name    : P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:27:13.07868+00:00
-- url     : https://prove2.me/theorems/826b099a-8072-52f5-b9a1-9a67ff0e7acb
-- title:
--   P2 M Ground Theory Heights  Heights one add norm Sq Sum pos b0879a88371d: P2 M Ground Theory Heights  Heights one add norm Sq Sum pos b0879a88371d
-- statement:
--   The P2 M Ground Theory Heights  Heights one add norm Sq Sum pos b0879a88371d construction uses the P2 M Ground Theory Heights  Heights one add norm Sq Sum pos b0879a88371d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L43-L44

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

theorem P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d (z : Fin N → ℂ) : 0 < 1 + normSqSum z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«one_add_normSqSum_pos» := P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d
