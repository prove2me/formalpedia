-- Prove2me | Theorems.hex_66.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_CP_lineOf_of_ne_f95b1b2080c1
-- name    : P2M_GroundTheory_Heights__Heights_CP_lineOf_of_ne_f95b1b2080c1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:20:51.312136+00:00
-- url     : https://prove2.me/theorems/660ed3b2-2d74-47ab-926a-4d176eb3d76d
-- title:
--   P2 M Ground Theory Heights  Heights CP line Of of ne f95b1b2080c1: P2 M Ground Theory Heights  Heights CP line Of of ne f95b1b2080c1
-- statement:
--   The P2 M Ground Theory Heights  Heights CP line Of of ne f95b1b2080c1 construction uses the P2 M Ground Theory Heights  Heights CP line Of of ne f95b1b2080c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/Statements.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/Statements.lean#L19-L20

import Mathlib
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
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
open scoped LinearAlgebra.Projectivization ComplexConjugate Matrix ENNReal
open MeasureTheory Set MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.CP
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_CP_lineOf_of_ne_f95b1b2080c1 {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) : lineOf v = Projectivization.mk ℂ v hv := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«lineOf_of_ne» := P2M_GroundTheory_Heights__Heights_CP_lineOf_of_ne_f95b1b2080c1
