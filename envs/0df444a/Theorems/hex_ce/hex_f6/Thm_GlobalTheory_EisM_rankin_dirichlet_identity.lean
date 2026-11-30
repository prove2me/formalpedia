-- Prove2me | Theorems.hex_ce.hex_f6.Thm_GlobalTheory_EisM_rankin_dirichlet_identity
-- name    : GlobalTheory.EisM.rankin_dirichlet_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:24:49.740667+00:00
-- url     : https://prove2.me/theorems/cef6d4fc-a0f0-5ac6-b584-17213952392b
-- title:
--   Eis M: rankin dirichlet identity
-- statement:
--   The Eis M construction uses the rankin dirichlet identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinDirichletSeriesIdentityHecke.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinDirichletSeriesIdentityHecke.lean#L16-L24

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_f8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinConvolutionCoeffStatement
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSummableTwistPowOfSqSummableStatement
import Definitions.hex_f6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesShiftTwistStatement
import Definitions.hex_d8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableBoundedMulOfSummableNormSqStatement
import Definitions.hex_08.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableMulDivisorSumStatement
import Definitions.hex_89.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSquaresEqStatement
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinDirichletSeriesIdentityHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.rankin_dirichlet_identity : ∀ (e : ℕ) (χ ψ θ g : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → (∀ m n, ψ (m * n) = ψ m * ψ n) → (∀ m n, θ (m * n) = θ m * θ n) → (∀ n, ‖χ n‖ ≤ 1 ∧ ‖ψ n‖ ≤ 1 ∧ ‖θ n‖ ≤ 1) → (∀ m n : ℕ, 0 < m → 0 < n → g m * g n = ∑ δ ∈ (Nat.gcd m n).divisors, χ δ * (δ : ℂ) ^ (2 * e) * g (m * n / δ ^ 2)) → (∀ t : ℝ, 0 < t → Summable fun n : ℕ => ‖g n‖ ^ 2 / (n : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) + t)) → ∀ b : ℕ → ℂ, (∀ n, n ≠ 0 → b n = ∑ p ∈ n.divisorsAntidiagonal, ψ p.1 * (p.1 : ℂ) ^ (e - 1) * θ p.2) → LSeriesSummable (fun n => g n * b n) ((2 * (e : ℝ) + s : ℝ) : ℂ) ∧ LSeries (fun n => χ n * ψ n * θ n) ((e + 1 : ℕ) + 2 * s) * LSeries (fun n => g n * b n) ((2 * (e : ℝ) + s : ℝ) : ℂ) = LSeries (fun n => ψ n * g n) ((e + 1 : ℝ) + s : ℝ) * LSeries (fun n => θ n * g n) ((2 * (e : ℝ) + s : ℝ) : ℂ) := by sorry
