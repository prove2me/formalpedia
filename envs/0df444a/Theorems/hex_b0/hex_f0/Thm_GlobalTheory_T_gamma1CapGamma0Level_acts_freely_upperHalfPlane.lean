-- Prove2me | Theorems.hex_b0.hex_f0.Thm_GlobalTheory_T_gamma1CapGamma0Level_acts_freely_upperHalfPlane
-- name    : GlobalTheory.T.gamma1CapGamma0Level_acts_freely_upperHalfPlane
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:03.096534+00:00
-- url     : https://prove2.me/theorems/b0f0bff4-da18-4ba6-a17b-d2a8d75d40e2
-- title:
--   T: gamma1 Cap Gamma0 Level acts freely upper Half Plane
-- statement:
--   The T construction uses the gamma1 Cap Gamma0 Level acts freely upper Half Plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Gamma1CapGamma0LevelActsFreelyUpperHalfPlaneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Gamma1CapGamma0LevelActsFreelyUpperHalfPlaneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Gamma1CapGamma0LevelActsFreelyUpperHalfPlane
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Gamma1CapGamma0LevelActsFreelyUpperHalfPlaneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gamma1CapGamma0Level_acts_freely_upperHalfPlane : ∀ (N l : ℕ), 4 ≤ N → ∀ γ ∈ Gam N l, ∀ z ∈ Hs, mob (ofSL γ) z = z → γ = 1 := by sorry
