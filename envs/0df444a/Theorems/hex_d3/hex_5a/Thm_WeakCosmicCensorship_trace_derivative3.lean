-- Prove2me | Theorems.hex_d3.hex_5a.Thm_WeakCosmicCensorship_trace_derivative3
-- name    : WeakCosmicCensorship.trace_derivative3
-- status  : Open
-- author  : @BishopWolf
-- created : 2026-12-06T00:26:42.951027+00:00
-- url     : https://prove2.me/theorems/d35af1ab-fc59-5093-a6b3-ab7264fe5fb7
-- title:
--   The derivative of the trace is the trace of the covariant derivative
-- statement:
--   Let $h$ be a symmetric three-dimensional metric field invertible at $x$, and $k$ a symmetric two-tensor, both $C^1$ at $x$. Let $\operatorname{tr}_h k=\sum_{ac}h^{ac}k_{ac}$ and $\nabla_b k_{ac}=\partial_b k_{ac}-\Gamma^{d}{}_{ba}k_{dc}-\Gamma^{d}{}_{bc}k_{ad}$.
--
--   **Conclusion:** for every $b$, $\partial_b(\operatorname{tr}_h k)=\sum_{ac}h^{ac}\nabla_b k_{ac}$.
--
--   The bare derivative of the trace also sees $\partial h^{ac}$; the identity says the Christoffel terms of the covariant derivative absorb exactly those, which is metric compatibility. It is what lets the momentum constraint be written as a covariant divergence.
--
--   **Evidence at publication:** verified symbolically for all $b$ at $x=(1/2,1/3,1/4)$, with the metric field above and $k$ with entries $1+x_0$, $x_1$, $x_1$, $2+x_2$, $1+x_0x_2$.
-- source:
--   Wald, General Relativity (1984) ch. 3, 10; Poisson, A Relativist's Toolkit, ch. 3; Gourgoulhon, 3+1 Formalism (2012)

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The chart derivative of the trace of a symmetric two-tensor is the trace of its covariant
derivative. -/
theorem trace_derivative3 (h k : Field3) (x : Coords3)
    (hh : ∀ a c : Fin 3, ContDiffAt ℝ 1 (fun y => h y a c) x)
    (hk : ∀ a c : Fin 3, ContDiffAt ℝ 1 (fun y => k y a c) x)
    (hdet : IsUnit (h x).det) (hsym : ∀ a b : Fin 3, h x a b = h x b a) (b : Fin 3) :
    pd3 b (fun y => tr3 h k y) x
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x := by
  sorry
end WeakCosmicCensorship
