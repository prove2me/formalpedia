-- Prove2me | Theorems.hex_c2.hex_b8.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.RatFE.mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:20.144661+00:00
-- url     : https://prove2.me/theorems/c2b8cbe0-2366-5e4c-8779-d4f38c9a4722
-- title:
--   Rat FE: mul
-- statement:
--   The Rat FE construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L171-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L171-L193

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul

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

theorem GroundTheory.Automorphic.GodementJacquet.RatFE.mul (h₁ : RatFE F γ₁ a₁ b₁) (h₂ : RatFE F γ₂ a₂ b₂) :
    RatFE F (γ₁ * γ₂) (fun s => a₁ s * a₂ s) (fun s => b₁ s * b₂ s) := by sorry
