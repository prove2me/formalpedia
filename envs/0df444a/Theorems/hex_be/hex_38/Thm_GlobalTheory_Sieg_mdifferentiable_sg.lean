-- Prove2me | Theorems.hex_be.hex_38.Thm_GlobalTheory_Sieg_mdifferentiable_sg
-- name    : GlobalTheory.Sieg.mdifferentiable_sg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:00:57.140742+00:00
-- url     : https://prove2.me/theorems/be386f74-b402-5ece-bcc3-b60130aaa7e5
-- title:
--   Sieg: mdifferentiable sg
-- statement:
--   The Sieg construction uses the mdifferentiable sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelFunctionHolomorphic.lean#L94-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelFunctionHolomorphic.lean#L94-L124

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model
open GlobalTheory GlobalTheory.Sieg
open Hol

theorem GlobalTheory.Sieg.mdifferentiable_sg :
    ∀ (c : ℕ) (x : Fin 2 → ℚ), admitted c x → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (sg c x) := by sorry
