-- Prove2me | Theorems.hex_9e.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_CP_unitaryAct_mk_d923408332ee
-- name    : P2M_GroundTheory_Heights__Heights_CP_unitaryAct_mk_d923408332ee
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:10:46.036775+00:00
-- url     : https://prove2.me/theorems/9ea03d51-60a7-5dbb-9fff-28f8d8bb6d74
-- title:
--   P2 M Ground Theory Heights  Heights CP unitary Act mk d923408332ee: P2 M Ground Theory Heights  Heights CP unitary Act mk d923408332ee
-- statement:
--   The P2 M Ground Theory Heights  Heights CP unitary Act mk d923408332ee construction uses the P2 M Ground Theory Heights  Heights CP unitary Act mk d923408332ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/Statements.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/Statements.lean#L39-L42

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

theorem P2M_GroundTheory_Heights__Heights_CP_unitaryAct_mk_d923408332ee (U : Matrix.unitaryGroup (Fin (N + 1)) ℂ) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) :
    unitaryAct U (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (Matrix.toLin' (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) v)
        (fun h0 => hv (unitary_injective U (by rw [h0, map_zero]))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«unitaryAct_mk» := P2M_GroundTheory_Heights__Heights_CP_unitaryAct_mk_d923408332ee
