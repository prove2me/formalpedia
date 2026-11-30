-- Prove2me | Theorems.hex_72.hex_4d.Thm_EthierKurtz_boundaryDiffusionGraph_dense_range
-- name    : EthierKurtz.boundaryDiffusionGraph_dense_range
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:25:45.858811+00:00
-- url     : https://prove2.me/theorems/724d3b28-6063-4cc3-8833-7e05a22f53d2
-- title:
--   Dense range of $I-G$ for the boundary diffusion graph
-- statement:
--   Let $-\infty\le r_0<r_1\le\infty$, let $a,b$ be continuous on $I^\circ=(r_0,r_1)$ with $a>0$ there, fix an interior reference point $r$, and let $q_0,q_1$ be boundary parameters with $q_i\in[0,1]$ whenever $r_i$ is a regular endpoint. Let $\mathcal A$ be the graph of $Gf=\tfrac a2f''+bf'$ on $C(\bar I)$ with the Feller boundary conditions of Ethier–Kurtz, Chapter 8, (1.8)–(1.11).
--
--   Then the range of $I-\mathcal A$ is dense in $C(\bar I)$:
--
--   $$
--   \overline{\{f-g:(f,g)\in\mathcal A\}}=C(\bar I).
--   $$
--
--   Equivalently, the resolvent equation
--
--   $$
--   f-\Big(\frac a2f''+bf'\Big)=h
--   $$
--
--   with the boundary conditions at $r_0$ and $r_1$ is solvable in the domain for a dense set of right-hand sides $h$. This is the range hypothesis of the Feller generation theorem (Ethier–Kurtz, Chapter 4, Theorem 2.2), and it is where the classification of endpoints into regular, exit, entrance, and natural determines which solutions of the homogeneous equation $\varphi=G\varphi$ are admissible at each endpoint.
--
--   **Formalization Note** The statement is written with $\lambda=1$, which is the value used in the reduction of the main theorem.
-- source:
--   Ethier and Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 8, Section 1, proof of Theorem 1.1, equations (1.1)-(1.11), pp. 366-367; hypotheses of Chapter 4, Theorem 2.2, p. 165. https://doi.org/10.1002/9780470316658

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EthierKurtz

theorem boundaryDiffusionGraph_dense_range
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
    Dense ((fun fg : C(Set.Icc r₀ r₁, ℝ) × C(Set.Icc r₀ r₁, ℝ) => fg.1 - fg.2) ''
      boundaryDiffusionGraph r₀ r₁ a b r q) := by sorry
