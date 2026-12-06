-- Prove2me | Theorems.hex_bf.hex_4f.Thm_WeakCosmicCensorship_codazzi
-- name    : WeakCosmicCensorship.codazzi
-- status  : Open
-- author  : @BishopWolf
-- created : 2026-12-05T23:31:18.502072+00:00
-- url     : https://prove2.me/theorems/bf4f9519-c953-5c23-922a-84c24dc3cdf2
-- title:
--   The Codazzi-Mainardi equation for a hypersurface of a Lorentzian manifold
-- statement:
--   Let $g$ be a Lorentzian metric, $\iota:\mathbb{R}^3\to U$ a $C^2$ immersion of a hypersurface with unit timelike normal $n$ orthogonal to the slice, $h_{ab}=g_{AB}\partial_a\iota^A\partial_b\iota^B$ the induced metric and $k_{ab}=-g_{AB}(\partial_a\partial_b\iota^A+\Gamma^A{}_{CD}\partial_a\iota^C\partial_b\iota^D)n^B$ the second fundamental form, with $D$ the covariant derivative of $h$.
--
--   **Conclusion:** for all $a,b,c$,
--   $$\sum_{ABCD} R_{ABCD}\partial_a\iota^A\partial_b\iota^B\partial_c\iota^C n^D \;=\; D_a k_{bc} - D_b k_{ac}.$$
--   This is the Codazzi-Mainardi equation: the ambient curvature component with one normal index measures the antisymmetrised derivative of the second fundamental form.
--
--   Contracting with $h^{ac}$ and using $R_{nb}=0$ in vacuum gives $D_a k^a{}_b - \partial_b(\operatorname{tr}_h k) = 0$, the momentum constraint.
-- source:
--   Wald, General Relativity (1984), ch. 10; Poisson, A Relativist's Toolkit, ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem codazzi (U : Set Coords) (g : MetricField) (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * n x D)
      = covDeriv3 (inducedMetric g ι) (secondFundForm g ι n) a b c x
        - covDeriv3 (inducedMetric g ι) (secondFundForm g ι n) b a c x := by sorry
end WeakCosmicCensorship
