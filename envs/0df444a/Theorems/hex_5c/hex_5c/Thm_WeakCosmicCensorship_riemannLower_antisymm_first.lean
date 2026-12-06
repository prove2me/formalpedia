-- Prove2me | Theorems.hex_5c.hex_5c.Thm_WeakCosmicCensorship_riemannLower_antisymm_first
-- name    : WeakCosmicCensorship.riemannLower_antisymm_first
-- status  : Open
-- author  : @BishopWolf
-- created : 2026-12-06T00:26:42.765483+00:00
-- url     : https://prove2.me/theorems/5c5c7315-1bbd-5267-8579-87c10df806a3
-- title:
--   Antisymmetry of the chart Riemann tensor in its first pair
-- statement:
--   Let $g$ be a metric field on $\mathbb{R}^4$, $C^2$ at a point $x$, symmetric at $x$, with $g(x)$ invertible. Build the Christoffel symbols $\Gamma^{a}{}_{bc}$ from $g$, let $R^{a}{}_{bcd}$ be the chart Riemann tensor, and $R_{abcd}=g_{ae}R^{e}{}_{bcd}$.
--
--   **Conclusion:** $R_{abcd}+R_{bacd}=0$ for all $a,b,c,d$.
--
--   This antisymmetry is not visible in the chart definition: it is equivalent to metric compatibility and needs the expansion of $R_{abcd}$ in second derivatives of $g$. Together with the last-pair antisymmetry and the Bianchi identity it gives pair exchange $R_{abcd}=R_{cdab}$.
--
--   **Evidence at publication:** all 256 index combinations checked symbolically on Schwarzschild ($M=1$, $r=3$, $\theta=1$).
-- source:
--   Wald, General Relativity (1984) ch. 3, 10; Poisson, A Relativist's Toolkit, ch. 3; Gourgoulhon, 3+1 Formalism (2012)

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The chart Riemann tensor, lowered with the metric, is antisymmetric in its first pair. -/
theorem riemannLower_antisymm_first (g : MetricField) (x : Coords)
    (hsm : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hsym : ∀ a b : Fin 4, g x a b = g x b a)
    (hinv : IsUnit (g x).det) (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 := by
  sorry
end WeakCosmicCensorship
