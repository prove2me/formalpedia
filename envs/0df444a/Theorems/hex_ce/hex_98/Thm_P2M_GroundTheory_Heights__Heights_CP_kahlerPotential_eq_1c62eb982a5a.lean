-- Prove2me | Theorems.hex_ce.hex_98.Thm_P2M_GroundTheory_Heights__Heights_CP_kahlerPotential_eq_1c62eb982a5a
-- name    : P2M_GroundTheory_Heights__Heights_CP_kahlerPotential_eq_1c62eb982a5a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:47.501974+00:00
-- url     : https://prove2.me/theorems/ce984bde-d9c0-4362-83d6-12a5b63989f8
-- title:
--   P2 M Ground Theory Heights  Heights CP kahler Potential eq 1c62eb982a5a: P2 M Ground Theory Heights  Heights CP kahler Potential eq 1c62eb982a5a
-- statement:
--   The P2 M Ground Theory Heights  Heights CP kahler Potential eq 1c62eb982a5a construction uses the P2 M Ground Theory Heights  Heights CP kahler Potential eq 1c62eb982a5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L97-L99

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
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_kahlerPotential_eq_1c62eb982a5a (i : Fin (N + 1)) (z : Fin N → ℂ) :
    kahlerPotential i z = Real.log (1 + normSqSum z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«kahlerPotential_eq» := P2M_GroundTheory_Heights__Heights_CP_kahlerPotential_eq_1c62eb982a5a
