-- Prove2me | Theorems.hex_bc.hex_ea.Thm_GlobalTheory_T_kummer_automorphism_moves_integers_almost_unit
-- name    : GlobalTheory.T.kummer_automorphism_moves_integers_almost_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:12:09.175207+00:00
-- url     : https://prove2.me/theorems/bceab106-8611-512b-b065-77063d6119eb
-- title:
--   T: kummer automorphism moves integers almost unit
-- statement:
--   The T construction uses the kummer automorphism moves integers almost unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerAutomorphismMovesIntegersAlmostUnitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerAutomorphismMovesIntegersAlmostUnitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerAutomorphismMovesIntegersAlmostUnit
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_a6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerAutomorphismMovesIntegersAlmostUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kummer_automorphism_moves_integers_almost_unit : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ F : Subfield L, ApproxRoot p v F → 0 < v (p : L) → v (p : L) < 1 → ∀ (G : Type) [Group G] [MulSemiringAction G L] (σ : G), (∀ x ∈ F, σ • x = x) → ∀ ζ α : L, IsPrimitiveRoot ζ p → α ≠ 0 → α ^ p ∈ F → σ • α = ζ * α → Moves v ⊤ σ := by sorry
