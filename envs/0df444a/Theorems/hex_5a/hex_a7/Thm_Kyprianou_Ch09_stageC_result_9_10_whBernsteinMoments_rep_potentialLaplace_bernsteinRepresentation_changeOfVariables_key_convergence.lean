-- Prove2me | Theorems.hex_5a.hex_a7.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T22:13:33.493276+00:00
-- url     : https://prove2.me/theorems/5aa71180-da6d-5b38-913e-7157d0a9ac3e
-- title:
--   KEY chain leaf KEY-CONV (corrected, repair R1): Post-Widder convergence — fractional moments of the Hausdorff approximants converge, and f x = ∫ u^(x-1) dγ
-- statement:
--   KEY chain leaf KEY-CONV (corrected, repair R1): Post-Widder convergence — the crux of the Bernstein extension build. Given a completely monotone f (v2 predicate) and a FINITE measure γ on [0,1] whose moments are f's integer values (f (k+1) = ∫ u^k dγ over Icc 0 1 for all k), then for every x > 0: (1) u ↦ u^(x−1) is integrable on Ioc 0 1 w.r.t. γ; (2) the fractional moments of the Hausdorff approximant measures γ_{1,m} (Bernstein weights of the sequence k ↦ f (k+1) at the nodes k/m) converge to ∫ u^(x−1) dγ; (3) f x = ∫ u^(x−1) dγ. Repair R1 (2026-12-06): the decomposition's printed form of this leaf is FALSE in substance in the Bochner-junk corner — with f ≡ 0 and γ = e^{1/u}·Leb on (0, 1/2], every moment integral is the junk value 0 (non-integrable integrand), so all moment equations hold while clause (1) fails at every x; the single added hypothesis IsFiniteMeasure γ (which the assembly's γ, produced by B2 as a FiniteMeasure coercion, satisfies) excludes the corner. The genuine content is falsify-verified numerically (mpmath, 40 dps, models f≡1, f=1/(1+θ), f=e^{−θ}): the fractional-moment sums converge to f(x) at rate ~m^{−1} (slower, ~m^{−0.6}, at the singular corner x=0.3 for f=1/(1+θ)), and the σ′-route sums Σₖ wˣ m k (k/m)^θ converge to f(x+θ), exactly in m at θ=1.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY/Post-Widder chain leaf KEY-CONV, corrected under repair R1, 2026-12-06.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence :
  ∀ (f : ℝ → ℝ) (γ : Measure ℝ),
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    γ (Set.Icc 0 1)ᶜ = 0 →
    IsFiniteMeasure γ →
    (∀ k : ℕ, f (k + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
    ∀ x : ℝ, 0 < x → IntegrableOn (fun u : ℝ => u ^ (x - 1)) (Set.Ioc 0 1) γ ∧
      Tendsto (fun m : ℕ => ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂
        (∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
          (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (1 + k + i))).toNNReal •
          Measure.dirac ((k : ℝ) / m))) atTop
        (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ)) ∧
      f x = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (x - 1) ∂γ := by
  sorry

end Kyprianou.Ch09
