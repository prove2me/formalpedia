-- Prove2me | Theorems.hex_ad.hex_93.Thm_PriorAgnosticAgg_RegGen_harmonic_quadratic_sandwich
-- name    : PriorAgnosticAgg.RegGen_harmonic_quadratic_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:52:57.142007+00:00
-- url     : https://prove2.me/theorems/ad93996a-d3cf-5be9-bbd9-355fb5c112d1
-- title:
--   Aggregators between the harmonic and quadratic means are general-minimax
-- statement:
--   **Every aggregator between the harmonic and quadratic means is general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with unknown state values (Section 4.2); its minimax value is $\tfrac14$ (Corollary 4.2). If $f$ is Borel measurable and
--   $$\frac{2x_1x_2}{x_1+x_2}\;\le\;f(x_1,x_2)\;\le\;\sqrt{\frac{x_1^2+x_2^2}{2}}\qquad\text{for all }x_1,x_2\in[0,1]$$
--   (the harmonic mean is read as $0$ at the origin), then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--
--   This band contains every power mean $M_p$ with $p\in[-1,2]$: harmonic, geometric, logarithmic, arithmetic, quadratic, and everything in between, together with all their convex combinations and any measurable selection. It strengthens the harmonic–arithmetic sandwich by enlarging the upper envelope from the arithmetic to the quadratic mean. Grid computations indicate that neither envelope can be pushed much further with a multiplier certificate: the band from the harmonic mean to $M_3$ already fails by about $10^{-5}$.
--
--   **Formalization Note** Lean's convention $x/0=0$ gives the harmonic mean the value $0$ at the origin.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 19, minimax value 1/4 on general structures)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_harmonic_quadratic_sandwich (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      2 * x₁ * x₂ / (x₁ + x₂) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
