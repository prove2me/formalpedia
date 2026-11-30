-- Prove2me | Theorems.hex_8c.hex_9a.Thm_EthierKurtz_boundaryDiffusionGraph_positive_maximum
-- name    : EthierKurtz.boundaryDiffusionGraph_positive_maximum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:25:36.368849+00:00
-- url     : https://prove2.me/theorems/8c9a91b3-b509-45df-aad8-2b795f0746f2
-- title:
--   Positive maximum principle for the boundary diffusion graph
-- statement:
--   Let $-\infty\le r_0<r_1\le\infty$, let $a,b$ be continuous on $I^\circ=(r_0,r_1)$ with $a>0$ there, fix an interior reference point $r$, and let $q_0,q_1$ be boundary parameters with $q_i\in[0,1]$ whenever the endpoint $r_i$ is regular (both endpoint tests $u(r_i),v(r_i)$ finite). Let $\mathcal A$ be the graph of
--
--   $$
--   Gf=\frac a2f''+bf'
--   $$
--
--   on $C(\bar I)$ with the Feller boundary conditions of Ethier–Kurtz, Chapter 8, (1.8)–(1.11).
--
--   Then $\mathcal A$ satisfies the **positive maximum principle**: if $(f,g)\in\mathcal A$ and $x_0\in\bar I$ satisfies
--
--   $$
--   f(x_0)=\max_{\bar I}f\ \ge 0,
--   $$
--
--   then $g(x_0)\le 0$.
--
--   At interior points this is the second-derivative test. At an endpoint it uses the boundary classification: the condition $Gf(r_i)=0$ at exit endpoints, the sign of the boundary equation with $q_i\in[0,1]$ at regular endpoints, and divergence of the scale–speed test $u(r_i)=\infty$ at entrance and natural endpoints. The positive maximum principle is the dissipativity and positivity hypothesis of the Feller generation theorem (Ethier–Kurtz, Chapter 4, Theorem 2.2).
--
--   **Formalization Note** Points of $\bar I$ are elements of `Set.Icc r₀ r₁` in `EReal`; the hypothesis on $q$ is exactly the one of the main theorem.
-- source:
--   Ethier and Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 8, Section 1, proof of Theorem 1.1, equations (1.1)-(1.11), pp. 366-367; hypotheses of Chapter 4, Theorem 2.2, p. 165. https://doi.org/10.1002/9780470316658

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EthierKurtz

theorem boundaryDiffusionGraph_positive_maximum
    (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (a b : ℝ → ℝ) (r : ℝ)
    (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q : Fin 2 → ℝ)
    (hq : ∀ i : Fin 2,
      let e := if i = 0 then r₀ else r₁
      let uv := diffusionBoundaryTests a b r e
      uv.1 < ∞ → uv.2 < ∞ → q i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ fg ∈ boundaryDiffusionGraph r₀ r₁ a b r q, ∀ x,
      (∀ y, fg.1 y ≤ fg.1 x) → 0 ≤ fg.1 x → fg.2 x ≤ 0 := by sorry
