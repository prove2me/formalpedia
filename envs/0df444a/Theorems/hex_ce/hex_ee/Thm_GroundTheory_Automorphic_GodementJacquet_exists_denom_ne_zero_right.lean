-- Prove2me | Theorems.hex_ce.hex_ee.Thm_GroundTheory_Automorphic_GodementJacquet_exists_denom_ne_zero_right
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_denom_ne_zero_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:24:35.416132+00:00
-- url     : https://prove2.me/theorems/ceee1fd2-5b71-5f0a-bffa-56e8cc1bd896
-- title:
--   Godement Jacquet: exists denom ne zero right
-- statement:
--   The Godement Jacquet construction uses the exists denom ne zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L22-L26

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

theorem GroundTheory.Automorphic.GodementJacquet.exists_denom_ne_zero_right (R : RatFunc ℂ) :
    ∃ s₁ : ℝ, ∀ s : ℂ, s₁ < s.re → R.denom.eval (qs F s) ≠ 0 := by sorry
