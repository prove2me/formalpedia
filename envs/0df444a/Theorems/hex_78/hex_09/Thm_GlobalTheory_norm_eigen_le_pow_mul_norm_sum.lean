-- Prove2me | Theorems.hex_78.hex_09.Thm_GlobalTheory_norm_eigen_le_pow_mul_norm_sum
-- name    : GlobalTheory.norm_eigen_le_pow_mul_norm_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T03:33:33.00729+00:00
-- url     : https://prove2.me/theorems/780939e3-88a4-4fc0-a9a3-df5824114e5a
-- title:
--   Global Theory: norm eigen le pow mul norm sum
-- statement:
--   The Global Theory construction uses the norm eigen le pow mul norm sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormEigenLePowMulNormSum.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormEigenLePowMulNormSum.lean#L8-L36

import Mathlib
import Definitions.hex_f0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormEigenLePowMulNormSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
open GlobalTheory

theorem GlobalTheory.norm_eigen_le_pow_mul_norm_sum {H κ : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [DecidableEq κ] (VV : Submodule ℂ H) (T : H →ₗ[ℂ] H) (lam : κ → ℂ) (s : κ) (Bd : ℝ)
    (hBd : 0 ≤ Bd) (E : Finset κ) :
    (∀ j ∈ E, 1 ≤ ‖lam s - lam j‖) → (∀ j ∈ E, ∀ x ∈ VV, ‖T x - lam j • x‖ ≤ Bd * ‖x‖) →
    ∀ v : κ → H, (∀ i, v i ∈ VV ∧ T (v i) = lam i • v i) →
      ‖v s‖ ≤ Bd ^ E.card * ‖v s + ∑ i ∈ E, v i‖ := by sorry
