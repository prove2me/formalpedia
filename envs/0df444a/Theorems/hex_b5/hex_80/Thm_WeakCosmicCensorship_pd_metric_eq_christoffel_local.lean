-- Prove2me | Theorems.hex_b5.hex_80.Thm_WeakCosmicCensorship_pd_metric_eq_christoffel_local
-- name    : WeakCosmicCensorship.pd_metric_eq_christoffel_local
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T12:31:52.962288+00:00
-- url     : https://prove2.me/theorems/b5806849-c0e3-5e12-be75-c636afa467fc
-- title:
--   Metric compatibility on a spacetime region
-- statement:
--   Let $g$ be a Lorentzian metric on an open set $U$, with chart Christoffel symbols $\Gamma^A{}_{BC}$.  At every point $x\in U$,
--   $$\partial_a g_{bc}(x)=\sum_e \Gamma^e{}_{ab}(x)\,g_{ec}(x)+\sum_e \Gamma^e{}_{ac}(x)\,g_{be}(x).$$
--
--   This is metric compatibility $\nabla g=0$ in the chart.  Unlike the global form, the symmetry hypothesis on $g$ is required only on the open region where $g$ is a Lorentzian spacetime metric, which is the form the Gauss-formula chain uses when it differentiates the ambient metric along an embedded slice.
-- source:
--   Wald, General Relativity (1984), ch. 3 (metric compatibility); Poisson, A Relativist’s Toolkit, ch. 3.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem pd_metric_eq_christoffel_local {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {x : Coords} (hx : x ∈ U) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by sorry
end WeakCosmicCensorship
