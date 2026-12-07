-- Prove2me | Theorems.hex_49.hex_b0.Thm_WeakCosmicCensorship_riemann3_lowered_firstKind
-- name    : WeakCosmicCensorship.riemann3_lowered_firstKind
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T10:55:07.278764+00:00
-- url     : https://prove2.me/theorems/49b0fab1-eaf9-5b40-a569-c3b25d12bfd0
-- title:
--   The lowered three-dimensional Riemann tensor in symbols of the first kind
-- statement:
--   Let $h$ be a metric field on the slice that is symmetric as a function of the point, and let $\Gamma^a{}_{bc}$ and $R^a{}_{bcd}$ be its chart Christoffel symbols and chart Riemann tensor. Writing $\Gamma_{pqr} = \sum_e \Gamma^e{}_{pq}\,h_{er}$ for the symbol of the first kind,
--   $$\sum_e h_{ae}R^e{}_{bcd} = \sum_e h_{ae}\big(\partial_c\Gamma^e{}_{bd} - \partial_d\Gamma^e{}_{bc}\big) + \sum_e \Gamma_{eca}\Gamma^e{}_{bd} - \sum_e \Gamma_{eda}\Gamma^e{}_{bc}.$$
--   The derivative part is literally the lowering of the $\partial\Gamma$ part of the Riemann tensor, so the content is that the quadratic part of the lowered tensor can be written with the metric absorbed into the first-kind symbol, using that both symbols are symmetric in the pair of indices the sums use. This is the intrinsic half of the Gauss equation: it identifies the intrinsic term with the expression the ambient side produces after the Gauss formula is substituted, and it is what remains after the $\partial\Gamma$ expansion has been collected.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; chart calculus of the development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

theorem riemann3_lowered_firstKind (h : Field3) (x : Coords3)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c d : Fin 3) :
    ∑ e : Fin 3, h x a e * riemann3 h e b c d x
      = ∑ e : Fin 3,
          h x a e * (pd3 c (christoffel3 h e b d) x - pd3 d (christoffel3 h e b c) x)
        + ∑ e : Fin 3, (∑ f : Fin 3, christoffel3 h f e c x * h x f a)
            * christoffel3 h e b d x
        - ∑ e : Fin 3, (∑ f : Fin 3, christoffel3 h f e d x * h x f a)
            * christoffel3 h e b c x := by
  sorry

end WeakCosmicCensorship
