-- Prove2me | Theorems.hex_50.hex_61.Thm_EthierKurtz_boundaryDiffusionGraph_reflect
-- name    : EthierKurtz.boundaryDiffusionGraph_reflect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:36:02.556633+00:00
-- url     : https://prove2.me/theorems/5061ab85-3a59-4524-83bb-8328174f6ff0
-- title:
--   Reflection symmetry of the boundary diffusion graph
-- statement:
--   Let $-\infty\le r_0<r_1\le\infty$, $a,b:\mathbb R\to\mathbb R$, $r\in\mathbb R$ and $q=(q_0,q_1)$. Consider the **reflected data**
--
--   $$
--   \tilde a(y)=a(-y),\qquad \tilde b(y)=-b(-y),\qquad \tilde r=-r,\qquad \tilde I=[-r_1,-r_0],\qquad \tilde q=(q_1,q_0),
--   $$
--
--   which describe the image of the diffusion $Gf=\tfrac a2f''+bf'$ under the reflection $x\mapsto -x$. Write $B(x)=\int_r^x 2b/a$ for the drift primitive (Ethier–Kurtz (8.1.3)) and $(u(e),v(e))$ for the endpoint tests (8.1.4)–(8.1.7). Then:
--
--   1. the drift primitive is reflected: $\tilde B(x)=B(-x)$ for every real $x$;
--   2. the endpoint tests are invariant: $(\tilde u(-e),\tilde v(-e))=(u(e),v(e))$ for every $e\in[-\infty,\infty]$, so reflection exchanges the boundary classes of $r_0$ and $r_1$;
--   3. the generator graph is reflected: if $(f,g)$ belongs to the graph of $G$ on $[r_0,r_1]$ with the Feller boundary conditions (8.1.8)–(8.1.11) and parameters $q$, and $\tilde f,\tilde g\in C([-r_1,-r_0])$ satisfy $\tilde f(x)=f(-x)$, $\tilde g(x)=g(-x)$ at real points, then $(\tilde f,\tilde g)$ belongs to the graph of $\tilde G$ on $[-r_1,-r_0]$ with parameters $\tilde q$.
--
--   This symmetry reduces every statement about the left endpoint $r_0$ to the corresponding statement about the right endpoint of the reflected problem; the sign $(-1)^i$ in the regular boundary condition is exactly what makes item 3 hold.
--
--   **Formalization Note** No hypotheses are needed. The reflected parameter vector is written `fun i => q (Fin.rev i)`, and $\tilde f,\tilde g$ are related to $f,g$ through their real restrictions.
-- source:
--   Ethier and Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 8, Section 1, equations (1.3)-(1.11) and Theorem 1.1, pp. 366-367 (symmetry of the endpoint conditions under x -> -x). https://doi.org/10.1002/9780470316658

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EthierKurtz

theorem boundaryDiffusionGraph_reflect (r₀ r₁ : EReal) (a b : ℝ → ℝ) (r : ℝ)
    (q : Fin 2 → ℝ) :
    (∀ x : ℝ, boundaryDriftPrimitive (fun y => a (-y)) (fun y => -b (-y)) (-r) x =
      boundaryDriftPrimitive a b r (-x)) ∧
    (∀ e : EReal, diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r) (-e) =
      diffusionBoundaryTests a b r e) ∧
    (∀ (f g : C(Set.Icc r₀ r₁, ℝ)) (f' g' : C(Set.Icc (-r₁) (-r₀), ℝ)),
      (∀ x : ℝ, intervalRealRestriction f' x = intervalRealRestriction f (-x)) →
      (∀ x : ℝ, intervalRealRestriction g' x = intervalRealRestriction g (-x)) →
      (f, g) ∈ boundaryDiffusionGraph r₀ r₁ a b r q →
      (f', g') ∈ boundaryDiffusionGraph (-r₁) (-r₀) (fun y => a (-y)) (fun y => -b (-y)) (-r)
        (fun i => q (Fin.rev i))) := by sorry
