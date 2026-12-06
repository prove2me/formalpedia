-- Prove2me | Theorems.hex_8b.hex_b5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_lim
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_lim
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T23:11:25.958983+00:00
-- url     : https://prove2.me/theorems/8bb5e314-96b5-5fa5-a8e9-e637f90762ae
-- title:
--   KEY-CONV sub-leaf CONV-LAPCONV: the Post-Widder node sums converge to f (x + theta)
-- statement:
--   KEY-CONV sub-leaf CONV-LAPCONV: the Post–Widder node sums converge to the shifted values of a completely monotone function. Let $f : \mathbb{R} \to \mathbb{R}$ be completely monotone in the corrected (v2) sense, $x > 0$ and $\theta > 0$. With the Post–Widder weights $w^x_m k = \binom{m}{k} \sum_{i=0}^{m-k} (-1)^i \binom{m-k}{i} f(x + k + i)$,
--   $$\sum_{k=0}^{m} w^x_m k \left(\frac{k}{m}\right)^{\theta} \longrightarrow f(x + \theta) \qquad (m \to \infty).$$
--   By CONV-NODESUM the left side is the Laplace integral $\int e^{-\theta t} d\sigma'_{x,m}$ of the pushed-forward approximant, so this is the analytic heart of KEY-CONV: the convergence of the binomial transforms of the difference sums of $f$. Falsify-first numerics (mpmath, 40 dps, models $f = 1$, $f = 1/(1+\cdot)$, $f = e^{-\cdot}$; $x \in \{0.3, 1, 2.3\}$, $\theta \in \{0.5, 1, 2\}$, $m \leq 200$) confirm the convergence with observed rate $O(m^{-1})$ for $\theta \geq 1/2$; at $\theta = 1$ the identity is exact in $m$ (sub-leaf CONV-LAP1). Named obstruction: the convergence is a binomial-transform asymptotic $\sum_j \binom{m}{j} f(x + j) \, \Delta^j(\cdot^{\theta})(0)$; Mathlib has no dominated-convergence theorem for binomial transforms and no Post–Widder inversion theorem, so the proof must dominate the $j$-sum directly from the complete-monotonicity derivative bounds (the bernK machinery of P1a/P1c and the FTC iteration of B1′/KEY-SHIFT are the technique donors; there is no statement-level donor at any class).
--
--   Formalization Note: complete monotonicity is the platform's v2 predicate; the weight is written out in full to match KEY-SHIFT/KEY-PW verbatim; the limit is over `atTop` on `ℕ`.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY-CONV sub-leaf CONV-LAPCONV, 2026-12-06.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_lim :
  ∀ (f : ℝ → ℝ), StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ x θ : ℝ, 0 < x → 0 < θ →
      Tendsto (fun m => ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ)))) * ((k : ℝ) / m) ^ θ) atTop (𝓝 (f (x + θ))) := by
  sorry

end Kyprianou.Ch09
