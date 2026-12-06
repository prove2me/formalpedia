-- Prove2me | Theorems.hex_5c.hex_79.Thm_WeakCosmicCensorship_gauss_curvature
-- name    : WeakCosmicCensorship.gauss_curvature
-- status  : Open
-- author  : @BishopWolf
-- created : 2026-12-05T23:24:45.896049+00:00
-- url     : https://prove2.me/theorems/5c79da5f-f2e0-5ef0-bcb7-2296ea31a78b
-- title:
--   The Gauss equation for a hypersurface of a Lorentzian manifold
-- statement:
--   Let $g$ be a Lorentzian metric on an open set $U$, let $\iota:\mathbb{R}^3\to U$ be a $C^2$ immersion whose image is a hypersurface with unit timelike normal $n$ ($g(n,n)=-1$, orthogonal to the slice), and let $h_{ab}=g_{AB}\partial_a\iota^A\partial_b\iota^B$ and $k_{ab}=-g_{AB}(\partial_a\partial_b\iota^A+\Gamma^A{}_{CD}\partial_a\iota^C\partial_b\iota^D)n^B$.
--
--   **Conclusion:** for all $a,b,c,d$,
--   $$\sum_{ABCD} R_{ABCD}\partial_a\iota^A\partial_b\iota^B\partial_c\iota^C\partial_d\iota^D = {}^3R_{abcd} + k_{ac}k_{bd} - k_{ad}k_{bc},$$
--   with $R_{ABCD}$ the ambient Riemann tensor lowered by $g$ and ${}^3R_{abcd}$ the Riemann tensor of $h$. Contracting twice with $h^{ac}h^{bd}$ gives $2G_{nn} = {}^3R + (\operatorname{tr}_h k)^2 - k_{ab}k^{ab}$, from which the Hamiltonian constraint follows in vacuum.
-- source:
--   Wald, General Relativity (1984), ch. 10; Poisson, A Relativist's Toolkit, ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem gauss_curvature (U : Set Coords) (g : MetricField) (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = riemann3 (inducedMetric g ι) a b c d x
        + secondFundForm g ι n x a c * secondFundForm g ι n x b d
        - secondFundForm g ι n x a d * secondFundForm g ι n x b c := by sorry
end WeakCosmicCensorship
