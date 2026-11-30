-- Prove2me | Theorems.hex_d7.hex_fb.Thm_GroundTheory_Automorphic_GodementJacquet_exists_norm_gt_eval_ne_zero
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_norm_gt_eval_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:21:06.574016+00:00
-- url     : https://prove2.me/theorems/d7fb24e0-561e-5989-b46c-f283f74b6e8b
-- title:
--   Godement Jacquet: exists norm gt eval ne zero
-- statement:
--   The Godement Jacquet construction uses the exists norm gt eval ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L14-L20

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GroundTheory.Automorphic.GodementJacquet.exists_norm_gt_eval_ne_zero {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℂ, B < ‖x‖ → Q.eval x ≠ 0 := by sorry
