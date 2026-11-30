-- Prove2me | Theorems.hex_84.hex_bd.Thm_GlobalTheory_T_parabolic_residue_sum_zero
-- name    : GlobalTheory.T.parabolic_residue_sum_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:50.509428+00:00
-- url     : https://prove2.me/theorems/84bd67f6-418f-450b-9e62-9d428a5e71d9
-- title:
--   T: parabolic residue sum zero
-- statement:
--   The T construction uses the parabolic residue sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicResidueSumZeroStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicResidueSumZeroStatement.lean#L7-L12

import Mathlib
import Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_29.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.parabolic_residue_sum_zero : ∀ {k : ℕ} (𝔞 : Submodule ℝ (A0 k)) (c : Finset (SV k) → A0 k → ℂ), IsGMFam 𝔞 c → ∀ Q ∈ parF 𝔞 ∅,
  ∀ b : A0 k, b ≠ 0 → ∀ x : A0 k, ⟪x, b⟫_ℝ = 0 →
  ∑ P ∈ parP 𝔞 Q, ∑ u ∈ (P \ Q).filter (fun u => ∃ r : ℝ, rt P u = r • b),
    ((√(Matrix.gram ℝ fun v : ↥(P \ Q) => rt P v).det : ℝ) : ℂ) * (∏ _v ∈ P \ Q, Complex.I)⁻¹ * c P x *
      ((⟪rt P u, b⟫_ℝ : ℂ)⁻¹ * ∏ v ∈ (P \ Q).erase u, (⟪x, rt P v⟫_ℝ : ℂ)⁻¹) = 0 := by sorry
