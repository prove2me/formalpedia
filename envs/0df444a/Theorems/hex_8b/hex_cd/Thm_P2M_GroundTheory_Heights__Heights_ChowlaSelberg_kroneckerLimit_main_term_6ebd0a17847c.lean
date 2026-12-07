-- Prove2me | Theorems.hex_8b.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_main_term_6ebd0a17847c
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_main_term_6ebd0a17847c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:15.497967+00:00
-- url     : https://prove2.me/theorems/8bcd332b-a337-51a0-84ff-82a2c1394c2a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit main term 6ebd0a17847c: P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit main term 6ebd0a17847c
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit main term 6ebd0a17847c construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg kronecker Limit main term 6ebd0a17847c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerLimit.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PKroneckerLimit.lean#L115-L121

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
import Definitions.hex_20.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
import Definitions.hex_e0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_ShiftedSumIntegralStatement
import Definitions.hex_02.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_CotangentSumStatement
import Definitions.hex_fb.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LogEtaStatement
import Definitions.hex_fa.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_GammaZetaLimitStatement
import Definitions.hex_06.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open Filter Topology Set
open scoped Real UpperHalfPlane ModularForm
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_main_term_6ebd0a17847c {y : ℝ} (hy : 0 < y) (c s : ℝ) (m : ℕ) :
    y ^ s * (c * (((m : ℝ) + 1) * y) ^ (1 - 2 * s)) =
      c * y ^ (1 - s) * (1 / (((m : ℝ) + 1) ^ (2 * s - 1))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«kroneckerLimit_main_term» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_main_term_6ebd0a17847c
