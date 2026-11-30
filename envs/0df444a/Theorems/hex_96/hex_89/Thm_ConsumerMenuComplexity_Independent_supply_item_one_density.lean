-- Prove2me | Theorems.hex_96.hex_89.Thm_ConsumerMenuComplexity_Independent_supply_item_one_density
-- name    : ConsumerMenuComplexity.Independent.supply_item_one_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:03.191667+00:00
-- url     : https://prove2.me/theorems/9689a41f-4c7d-515d-959e-5de55533a035
-- title:
--   Item-1 supply as an integral against $-f'$
-- statement:
--   Let $f$ be a probability density on $(0,\infty)$ satisfying conditions (F1) and (F2) of Lemma 5.2, let $D_2$ be any probability law of the second value, and let $M$ be an admissible mechanism. Then the function $(t,b)\mapsto -f'(t)\,\big(u^M(t,b)-u^M(0,b)\big)$ is integrable on $(0,\infty)\times\mathbb R_{\ge0}$ with respect to $dt\otimes D_2$, and
--
--   $$\mathbb E_{f\times D_2}\big[x_1^M(v_1,v_2)\big]=\int\!\!\int_0^\infty \big(-f'(t)\big)\,\big(u^M(t,b)-u^M(0,b)\big)\,dt\,dD_2(b).$$
--
--   This is the integration-by-parts step of the source (equations (7)-(8)): since $x_1^M(\cdot,b)$ is a subgradient of $u^M(\cdot,b)$ and $f(s)=\int_s^\infty(-f'(t))\,dt$, the expected item-1 allocation becomes an integral of utility increments against the nonnegative weight $-f'$. It is the supply identity for item 1 used in Lemma 5.2 and equation (12).
--
--   **Formalization Note** $f'$ is Lean's `deriv f`; by (F2) it is nonpositive wherever $f$ is differentiable, which is all of $(0,\infty)$ outside a locally finite set.
-- source:
--   Goldner–Mohan–Phung, On the Menu Complexity of Consumer Utility Maximization (STOC 2027 submission #10, Nov 3 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/10.pdf, proof of Lemma 5.2, equations (7)-(8), PDF p.17-18 (printed p.16-17)

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped ENNReal NNReal

namespace ConsumerMenuComplexity.Independent

/-- Item-1 supply via the envelope theorem and Fubini (proof of Lemma 5.2, eq. (7)-(8), PDF p.16-17):
the expected item-1 allocation equals `∫∫ (-f'(t)) (u(t,v₂) - u(0,v₂)) dt dD₂(v₂)`. -/
theorem supply_item_one_density (f : ℝ → ℝ) (hf : IsDensity f) (hF1 : F1 f) (hF2 : F2 f)
    (D₂ : Measure ℝ≥0) [IsProbabilityMeasure D₂] (M : Mechanism) (hM : Admissible M) :
    Integrable (fun p : ℝ × ℝ≥0 => -deriv f p.1 *
        (utility M (typeAt p.1.toNNReal p.2) - utility M (typeAt 0 p.2)))
      ((volume.restrict (Set.Ioi (0:ℝ))).prod D₂) ∧
    supply (productLaw (densityLaw f) D₂) M 0 =
      ∫ p, -deriv f p.1 * (utility M (typeAt p.1.toNNReal p.2) - utility M (typeAt 0 p.2))
        ∂((volume.restrict (Set.Ioi (0:ℝ))).prod D₂) := by sorry

end ConsumerMenuComplexity.Independent
