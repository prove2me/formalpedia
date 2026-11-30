-- Prove2me | Theorems.hex_85.hex_89.Thm_GlobalTheory_T_approxPthRoot_closed_mul_div_pow
-- name    : GlobalTheory.T.approxPthRoot_closed_mul_div_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:52.389103+00:00
-- url     : https://prove2.me/theorems/85896d55-9c93-5def-8192-7181f759be08
-- title:
--   T: approx Pth Root closed mul div pow
-- statement:
--   The T construction uses the approx Pth Root closed mul div pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApproxPthRootClosedMulDivPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApproxPthRootClosedMulDivPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxPthRootClosedMulDivPow
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_93.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxPthRootClosedMulDivPowStatement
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

theorem GlobalTheory.T.approxPthRoot_closed_mul_div_pow : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ) (F : Subfield L) (θ : ℝ≥0), θ < 1 → ∀ u u' : L, (∃ w ∈ F, v (u - w ^ p) ≤ θ * v u) → (∃ w ∈ F, v (u' - w ^ p) ≤ θ * v u') → (∃ w ∈ F, v (u * u' - w ^ p) ≤ θ * v (u * u')) ∧ (u' ≠ 0 → ∃ w ∈ F, v (u / u' - w ^ p) ≤ θ * v (u / u')) ∧ ∀ k : ℕ, ∃ w ∈ F, v (u ^ k - w ^ p) ≤ θ * v (u ^ k) := by sorry
