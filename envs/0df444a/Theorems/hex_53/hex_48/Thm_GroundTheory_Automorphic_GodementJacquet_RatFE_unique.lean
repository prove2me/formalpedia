-- Prove2me | Theorems.hex_53.hex_48.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_unique
-- name    : GroundTheory.Automorphic.GodementJacquet.RatFE.unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:19.797135+00:00
-- url     : https://prove2.me/theorems/53481e1d-1404-521d-ae45-b98c6a691ba3
-- title:
--   Rat FE: unique
-- statement:
--   The Rat FE construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L195-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L195-L210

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
open GroundTheory.Automorphic.GodementJacquet.RatFE
variable {γ γ' γ₁ γ₂ : RatFunc ℂ} {a b a₁ a₂ b₁ b₂ : ℂ → ℂ}

theorem GroundTheory.Automorphic.GodementJacquet.RatFE.unique (h : RatFE F γ a b) (h' : RatFE F γ' a b)
    (ha : ∀ t : ℝ, ∃ s : ℂ, t < s.re ∧ a s ≠ 0) : γ = γ' := by sorry
