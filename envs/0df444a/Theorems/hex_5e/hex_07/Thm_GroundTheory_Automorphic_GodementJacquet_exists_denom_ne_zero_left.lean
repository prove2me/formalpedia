-- Prove2me | Theorems.hex_5e.hex_07.Thm_GroundTheory_Automorphic_GodementJacquet_exists_denom_ne_zero_left
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_denom_ne_zero_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:24:31.513892+00:00
-- url     : https://prove2.me/theorems/5e0717a7-3120-58e9-b14a-ef7843582366
-- title:
--   Godement Jacquet: exists denom ne zero left
-- statement:
--   The Godement Jacquet construction uses the exists denom ne zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L28-L36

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

theorem GroundTheory.Automorphic.GodementJacquet.exists_denom_ne_zero_left (R : RatFunc ℂ) :
    ∃ s₁ : ℝ, ∀ s : ℂ, s.re < -s₁ → R.denom.eval (qs F s) ≠ 0 := by sorry
