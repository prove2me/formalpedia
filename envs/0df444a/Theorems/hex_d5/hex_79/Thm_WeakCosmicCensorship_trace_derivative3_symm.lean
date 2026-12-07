-- Prove2me | Theorems.hex_d5.hex_79.Thm_WeakCosmicCensorship_trace_derivative3_symm
-- name    : WeakCosmicCensorship.trace_derivative3_symm
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T08:53:45.704593+00:00
-- url     : https://prove2.me/theorems/d579d2e5-8403-5b08-a975-828a96318344
-- title:
--   The derivative of the trace is the trace of the covariant derivative
-- statement:
--   Let $h$ be a slice metric that is **symmetric as a field** near $x$ and $k$ any two-tensor, both of class $C^1$ at $x$, with $h(x)$ invertible. Then the chart derivative of the trace $\operatorname{tr}_h k = h^{ac}k_{ac}$ is the trace of the covariant derivative,
--   $$\partial_b \operatorname{tr}_h k = \sum_{a,c} h^{ac}\, D_b k_{ac}.$$
--   This is the identity that turns the divergence term of the momentum constraint into $D_a k^a{}_b - \partial_b(\operatorname{tr}_h k)$. The hypothesis is the symmetry of the field, not merely its value at the point: the derivation differentiates the metric in a neighbourhood. No symmetry of $k$ is needed.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; E. Poisson, A Relativist's Toolkit (2004), Section 3.1

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The chart derivative of the trace of a symmetric two-tensor is the trace of its covariant
derivative. -/
theorem trace_derivative3_symm (h k : Field3) (x : Coords3)
    (hh : ∀ a c : Fin 3, ContDiffAt ℝ 1 (fun y => h y a c) x)
    (hk : ∀ a c : Fin 3, ContDiffAt ℝ 1 (fun y => k y a c) x)
    (hdet : IsUnit (h x).det) (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a)
    (b : Fin 3) :
    pd3 b (fun y => tr3 h k y) x
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x := by
  sorry

end WeakCosmicCensorship
