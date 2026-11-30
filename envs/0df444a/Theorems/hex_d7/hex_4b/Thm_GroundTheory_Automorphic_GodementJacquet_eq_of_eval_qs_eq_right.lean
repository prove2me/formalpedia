-- Prove2me | Theorems.hex_d7.hex_4b.Thm_GroundTheory_Automorphic_GodementJacquet_eq_of_eval_qs_eq_right
-- name    : GroundTheory.Automorphic.GodementJacquet.eq_of_eval_qs_eq_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:20:44.551876+00:00
-- url     : https://prove2.me/theorems/d74b16c8-b39d-5943-bffc-c0cee1b5190e
-- title:
--   Godement Jacquet: eq of eval qs eq right
-- statement:
--   The Godement Jacquet construction uses the eq of eval qs eq right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L61-L67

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

theorem GroundTheory.Automorphic.GodementJacquet.eq_of_eval_qs_eq_right {R₁ R₂ : RatFunc ℂ} {s₁ : ℝ}
    (h : ∀ s : ℂ, s₁ < s.re →
      R₁.eval (RingHom.id ℂ) (qs F s) = R₂.eval (RingHom.id ℂ) (qs F s)) : R₁ = R₂ := by sorry
