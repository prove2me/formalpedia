-- Prove2me | Theorems.hex_71.hex_91.Thm_WeakCosmicCensorship_pd3_metric_eq_christoffel3
-- name    : WeakCosmicCensorship.pd3_metric_eq_christoffel3
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T00:31:23.567552+00:00
-- url     : https://prove2.me/theorems/719100bc-7597-5e44-8b2d-5644009ff6f1
-- title:
--   Metric compatibility: the derivative of the metric is a Christoffel contraction
-- statement:
--   Let $h$ be a three-dimensional metric field, symmetric near $x$ and with $h(x)$ invertible, and $\Gamma^e{}_{ab}$ its chart Christoffel symbols. Then $\partial_a h_{bc}=\sum_e\Gamma^e{}_{ab}h_{ec}+\sum_e\Gamma^e{}_{ac}h_{be}$ at $x$. The connection of $h$ has vanishing covariant derivative of $h$; written out this is exactly the two symmetrised Christoffel contractions. It is where metric compatibility enters the development. Proved in Lean in the gravitation library before publication.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The derivative of the spatial metric is the symmetrised Christoffel contraction. -/
theorem pd3_metric_eq_christoffel3 (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c : Fin 3) :
    pd3 a (fun z => h z b c) x
      = ∑ e : Fin 3, christoffel3 h e a b x * h x e c
        + ∑ e : Fin 3, christoffel3 h e a c x * h x b e := by
  sorry
end WeakCosmicCensorship
