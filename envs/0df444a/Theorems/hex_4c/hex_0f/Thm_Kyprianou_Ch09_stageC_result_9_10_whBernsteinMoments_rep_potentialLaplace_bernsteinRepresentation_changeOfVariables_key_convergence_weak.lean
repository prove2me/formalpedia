-- Prove2me | Theorems.hex_4c.hex_0f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_weak
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_weak
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T23:11:31.4769+00:00
-- url     : https://prove2.me/theorems/4c0fb4d0-553f-53ad-9701-057dce358c16
-- title:
--   KEY-CONV sub-leaf CONV-WEAK: the base-point-1 Post-Widder measures converge weakly to the representing measure
-- statement:
--   KEY-CONV sub-leaf CONV-WEAK: the base-point-$1$ Post–Widder measures converge weakly to any representing measure. Let $f$ be completely monotone (v2 sense), let $a_k = f(k + 1)$, and let $\gamma_{1,m}$ be the finitely supported measures of KEY-SHIFT/KEY-PW at base point $1$ (atoms at $k/m$ with masses $(w^1_m k).toNNReal$). If $\gamma$ is a finite measure supported on $[0, 1]$ with the same moments, $\int_{[0,1]} u^k d\gamma = a_k$ for all $k$, then for every $g$ continuous on $[0, 1]$,
--   $$\int_{[0,1]} g \, d\gamma_{1,m} \longrightarrow \int_{[0,1]} g \, d\gamma \qquad (m \to \infty).$$
--   Proof route: by B2-W2 the moments of $\gamma_{1,m}$ converge to $a_k$; polynomials are uniformly dense in $C([0,1])$ (Weierstrass/Stone–Weierstrass), the total masses are constantly $f(1)$ (the mass identity), and a $3\varepsilon$ argument over the polynomial approximation closes the convergence; uniqueness of the Hausdorff moment problem is the classical content. This gives clause (2) of KEY-CONV for every $x > 1$ (apply at base point $1$ to the integrand $u \mapsto u^{x-1} g$... precisely: with $g(u) = u^{x-1}$ continuous on $[0,1]$ for $x > 1$).
--
--   Formalization Note: $\gamma_{1,m}$ is written in the exact finite-sum form published in KEY-PW R1 at $x = 1$; the moment hypothesis uses ordinary powers $u^k$ on $[0,1]$, matching B2.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY-CONV sub-leaf CONV-WEAK, 2026-12-06.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_weak :
  ∀ (f : ℝ → ℝ), StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ (γ : Measure ℝ),
      γ (Set.Icc 0 1)ᶜ = 0 →
      IsFiniteMeasure γ →
      (∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
      ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc 0 1) →
        Tendsto (fun m => ∫ u in Set.Icc (0 : ℝ) 1, g u
          ∂(∑ k ∈ Finset.range (m + 1), (((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f ((1 : ℝ) + (k : ℝ) + (i : ℝ))))).toNNReal • Measure.dirac ((k : ℝ) / m))) atTop
          (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ)) := by
  sorry

end Kyprianou.Ch09
