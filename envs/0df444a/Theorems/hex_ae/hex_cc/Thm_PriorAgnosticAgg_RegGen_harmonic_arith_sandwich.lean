-- Prove2me | Theorems.hex_ae.hex_cc.Thm_PriorAgnosticAgg_RegGen_harmonic_arith_sandwich
-- name    : PriorAgnosticAgg.RegGen_harmonic_arith_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:45:44.290029+00:00
-- url     : https://prove2.me/theorems/aecc91eb-16b4-5a63-b96d-29b66406e293
-- title:
--   Aggregators between the harmonic and arithmetic means are general-minimax
-- statement:
--   **Every aggregator between the harmonic and arithmetic means is general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with unknown state values (Section 4.2); its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   1. Let $f$ be Borel measurable with
--   $$\frac{2x_1x_2}{x_1+x_2}\;\le\;f(x_1,x_2)\;\le\;\frac{x_1+x_2}{2}\qquad\text{for all }x_1,x_2\in[0,1]$$
--   (the harmonic mean is read as $0$ at $x_1=x_2=0$). Then $R_{\mathrm{Gen}}(f)=\tfrac14$.
--   2. In particular the harmonic mean itself is general-minimax:
--   $$R_{\mathrm{Gen}}\Bigl(\frac{2x_1x_2}{x_1+x_2}\Bigr)=\tfrac14 .$$
--
--   The sandwich contains the geometric mean, the logarithmic mean, all power means of order $p\in[-1,1]$, and every convex combination of these. So any reasonable "averaging" of two forecasts below the arithmetic mean attains the minimax value on general structures. Taking the upper side to be the arithmetic mean is essential: $\max(x_1,x_2)$ has worst-case regret about $0.301$.
--
--   **Formalization Note** Lean's convention $x/0=0$ gives the value $0$ of the harmonic mean at the origin.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 19, minimax value 1/4 on general structures)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_harmonic_arith_sandwich :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        2 * x₁ * x₂ / (x₁ + x₂) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => 2 * x₁ * x₂ / (x₁ + x₂)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
