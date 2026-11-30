-- Prove2me | Theorems.hex_cc.hex_c7.Thm_GroundTheory_Automorphic_GodementJacquet_eq_of_eval_qs_eq_left
-- name    : GroundTheory.Automorphic.GodementJacquet.eq_of_eval_qs_eq_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:21:06.022136+00:00
-- url     : https://prove2.me/theorems/ccc706d3-02af-5121-9e47-1fcfbeef7516
-- title:
--   Godement Jacquet: eq of eval qs eq left
-- statement:
--   The Godement Jacquet construction uses the eq of eval qs eq left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L69-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L69-L86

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

theorem GroundTheory.Automorphic.GodementJacquet.eq_of_eval_qs_eq_left {R₁ R₂ : RatFunc ℂ} {s₁ : ℝ}
    (h : ∀ s : ℂ, s.re < s₁ →
      R₁.eval (RingHom.id ℂ) (qs F s) = R₂.eval (RingHom.id ℂ) (qs F s)) : R₁ = R₂ := by sorry
