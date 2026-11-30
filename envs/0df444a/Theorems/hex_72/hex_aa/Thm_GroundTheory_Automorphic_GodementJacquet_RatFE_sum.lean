-- Prove2me | Theorems.hex_72.hex_aa.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_sum
-- name    : GroundTheory.Automorphic.GodementJacquet.RatFE.sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:14.735726+00:00
-- url     : https://prove2.me/theorems/72aaef11-6152-58a7-b6cc-372c17f19991
-- title:
--   Rat FE: sum
-- statement:
--   The Rat FE construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L161-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean#L161-L169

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

theorem GroundTheory.Automorphic.GodementJacquet.RatFE.sum {ι : Type*} (s : Finset ι) {a b : ι → ℂ → ℂ} (h : ∀ i ∈ s, RatFE F γ (a i) (b i)) :
    RatFE F γ (fun z => ∑ i ∈ s, a i z) (fun z => ∑ i ∈ s, b i z) := by sorry
