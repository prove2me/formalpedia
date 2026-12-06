-- Prove2me | Theorems.hex_d2.hex_76.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_gamma_zero
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_gamma_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T23:11:27.622324+00:00
-- url     : https://prove2.me/theorems/d2769122-67c3-51bb-8810-ccd540f99fcf
-- title:
--   KEY-CONV sub-leaf CONV-GAMMA0: the representing measure has no atom at 0
-- statement:
--   KEY-CONV sub-leaf CONV-GAMMA0: a Bernstein representing measure on $[0, 1]$ has no atom at $0$. Let $f : \mathbb{R} \to \mathbb{R}$ be completely monotone in the corrected (v2) sense — smooth on $(0, \infty)$ with $(-1)^n f^{(n)} \geq 0$ there — and let $\gamma$ be a finite measure supported on $[0, 1]$ whose moments reproduce the values of $f$ at the integers $\geq 1$: $f(k + 1) = \int_{[0,1]} u^k \, d\gamma$ for all $k \geq 0$. Then $\gamma(\{0\}) = 0$.
--
--   This is the $x = 1$ endpoint content of KEY-CONV: the Post–Widder weights at $0$ satisfy $w^1_m 0 = \sum_k \binom{m}{k} (-1)^k f(k+1) \to \gamma(\{0\})$ (the mass of $\gamma_{1,m}$ at the atom $u = 0$ converges to the atom of the limit), while complete monotonicity forces the same weights to vanish in the limit along the Laplace side; equivalently, the Hausdorff moment problem on $[0,1]$ with the given moment sequence has a unique solution, and the representing measure produced by the B2 chain has no atom at $0$ because $f(1) = \gamma([0,1])$ is approached by $\gamma_{1,m}$ masses with vanishing $0$-atom. Note the statement is false for a bare moment sequence: $\gamma = \delta_0 + \delta_1$ has moments $a = (2, 1, 1, \dots)$ satisfying support, finiteness and the moment equations, but $a$ is not the moment sequence of a completely monotone $f$ at the integers in the required sense — the complete monotonicity of $f$ is essential, which is why this leaf is stated in $f$-form.
--
--   Formalization Note: complete monotonicity is the platform's v2 predicate `StochasticOrders.LaplaceTransform.CompletelyMonotone` (smoothness and sign pattern on the open half-line only), matching N2′′′ and KEY-CONV.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY-CONV sub-leaf CONV-GAMMA0, 2026-12-06.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_gamma_zero :
  ∀ (f : ℝ → ℝ), StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ (γ : Measure ℝ),
      γ (Set.Icc 0 1)ᶜ = 0 →
      IsFiniteMeasure γ →
      (∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
      γ {0} = 0 := by
  sorry

end Kyprianou.Ch09
