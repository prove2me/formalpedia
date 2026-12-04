-- Prove2me | Theorems.hex_d0.hex_06.Thm_GlobalTheory_T_integral_right_inverse_exists
-- name    : GlobalTheory.T.integral_right_inverse_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:41.699462+00:00
-- url     : https://prove2.me/theorems/d006dd2e-138f-55a0-9159-82a4d81283c5
-- title:
--   T: integral right inverse exists
-- statement:
--   The T construction uses the integral right inverse exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExistsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExistsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_5f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExistsStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_right_inverse_exists : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (i₀ : Fin n) (j₀ : Fin d) (ϖ : kˣ), IsUnif ϖ → ∀ (p₁ p₂ : Matrix (Fin n) (Fin d) k), (∀ i j, valuation k (p₁ i j) ≤ 1) → (∀ j, p₁ i₀ j = if j = j₀ then 1 else 0) → (∀ i, i ≠ i₀ → p₁ i j₀ = 0) → (∀ i, p₂ i j₀ = 0) → (∃ S : Matrix (Fin d) (Fin n) k, (∀ j i, valuation k (S j i) ≤ 1) ∧ (∀ i, S j₀ i = 0) ∧ p₂ * S = 1) → ∀ Z₁ ∈ box ϖ p₁ (fun _ => 1), ∀ Z₂ ∈ box ϖ p₂ (fun _ => 1), ∃ (g : GL (Fin n) k) (h : GL (Fin d) k), (∀ i j, valuation k (g.1 i j) ≤ 1) ∧ (∀ i j, valuation k ((g⁻¹).1 i j) ≤ 1) ∧ (∀ i j, valuation k (h.1 i j) ≤ 1) ∧ (∀ i j, valuation k ((h⁻¹).1 i j) ≤ 1) ∧ (∀ i j, valuation k (((g.1)ᵀ * Z₁ * h.1) i j) ≤ 1) ∧ (∀ j, ((g.1)ᵀ * Z₁ * h.1) i₀ j = if j = j₀ then 1 else 0) ∧ (∀ i, i ≠ i₀ → ((g.1)ᵀ * Z₁ * h.1) i j₀ = 0) ∧ (∀ i, (Z₂ * h.1) i j₀ = 0) ∧ ∃ S' : Matrix (Fin d) (Fin n) k, (∀ j i, valuation k (S' j i) ≤ 1) ∧ (∀ i, S' j₀ i = 0) ∧ Z₂ * h.1 * S' = 1 := by sorry
