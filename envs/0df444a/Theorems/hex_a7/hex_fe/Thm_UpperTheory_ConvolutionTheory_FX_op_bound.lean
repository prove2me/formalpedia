-- Prove2me | Theorems.hex_a7.hex_fe.Thm_UpperTheory_ConvolutionTheory_FX_op_bound
-- name    : UpperTheory.ConvolutionTheory.FX.op_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:51.598759+00:00
-- url     : https://prove2.me/theorems/a7fe87fa-98f6-4140-925b-cfad2eb71582
-- title:
--   FX: op bound
-- statement:
--   The FX construction uses the op bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/OpBound.lean#L41-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/OpBound.lean#L41-L97

import Mathlib
import Definitions.hex_fc.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_OpBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology

theorem UpperTheory.ConvolutionTheory.FX.op_bound :
    ∀ (Z : Type) (Q : ℕ → MvPolynomial Z ℂ) (K₀ D : ℝ), 0 ≤ D → (∀ k, (Q k).totalDegree ≤ k) → (∀ k, (∑ α ∈ (Q k).support, ‖(Q k).coeff α‖) ≤ K₀ ^ (k + 1) / k.factorial) → ∃ C' : ℝ, 1 ≤ C' ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (T : MvPolynomial Z ℂ →ₗ[ℂ] V) (K : ℝ), 0 ≤ K →
    ((∀ m : Z →₀ ℕ, ‖T (monomial m 1)‖ ≤ K * D ^ m.degree) → Summable (fun k => ‖T (Q k)‖) ∧ ∀ d e : ℕ, ‖∑ k ∈ Finset.Ioc d e, T (Q k)‖ ≤ K * C' ^ (d + 1) / d.factorial) ∧
    ∀ d : ℕ, (∀ m : Z →₀ ℕ, m.degree ≤ d → ‖T (monomial m 1)‖ ≤ K * D ^ d) → ‖∑ k ∈ Finset.range (d + 1), T (Q k)‖ ≤ K * C' ^ (d + 1) := by sorry
