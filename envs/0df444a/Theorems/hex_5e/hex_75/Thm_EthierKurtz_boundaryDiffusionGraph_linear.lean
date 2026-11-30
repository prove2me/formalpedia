-- Prove2me | Theorems.hex_5e.hex_75.Thm_EthierKurtz_boundaryDiffusionGraph_linear
-- name    : EthierKurtz.boundaryDiffusionGraph_linear
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:25:27.362245+00:00
-- url     : https://prove2.me/theorems/5e7543ef-6881-5ff5-91c7-ab1891ff80be
-- title:
--   Linearity of the boundary diffusion graph and $(1,0)$ in the graph
-- statement:
--   Let $-\infty\le r_0<r_1\le\infty$, let $a,b:\mathbb R\to\mathbb R$, let $r\in\mathbb R$ and $q=(q_0,q_1)\in\mathbb R^2$. Write $\bar I=[r_0,r_1]$ for the compact interval of the extended real line and let
--
--   $$
--   \mathcal A=\{(f,g)\in C(\bar I)\times C(\bar I)\}
--   $$
--
--   be the graph of the one-dimensional diffusion operator $Gf=\tfrac a2 f''+bf'$ with the Feller boundary conditions of Ethier–Kurtz, Chapter 8, (1.8)–(1.11): $f$ is $C^2$ on the open interior, $g=Gf$ there, $g\to0$ at an exit endpoint, and at a regular endpoint $r_i$ the limits $H=\lim g$, $L=\lim e^{B}f'$ exist and satisfy $q_iH=(-1)^i(1-q_i)L$.
--
--   Then $\mathcal A$ is a linear subspace of $C(\bar I)\times C(\bar I)$ containing the pair $(1,0)$:
--
--   1. $(0,0)\in\mathcal A$;
--   2. $(f_1,g_1),(f_2,g_2)\in\mathcal A\Rightarrow(f_1+f_2,g_1+g_2)\in\mathcal A$;
--   3. $(f,g)\in\mathcal A$, $c\in\mathbb R\Rightarrow(cf,cg)\in\mathcal A$;
--   4. $(1,0)\in\mathcal A$, i.e. constants lie in the domain and are annihilated by $G$.
--
--   This lets the graph be used as a linear operator (a submodule of the product space) in the Hille–Yosida/Feller generation theorem, and item 4 is the conservativity hypothesis of Ethier–Kurtz, Chapter 4, Theorem 2.2.
--
--   **Formalization Note** No hypotheses on $a$, $b$, $r$, or $q$ are needed: every defining condition of the graph is linear in the pair $(f,g)$.
-- source:
--   Ethier and Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 8, Section 1, proof of Theorem 1.1, equations (1.1)-(1.11), pp. 366-367; hypotheses of Chapter 4, Theorem 2.2, p. 165. https://doi.org/10.1002/9780470316658

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EthierKurtz

theorem boundaryDiffusionGraph_linear (r₀ r₁ : EReal) (a b : ℝ → ℝ) (r : ℝ)
    (q : Fin 2 → ℝ) :
    (0 : C(Set.Icc r₀ r₁, ℝ) × C(Set.Icc r₀ r₁, ℝ)) ∈ boundaryDiffusionGraph r₀ r₁ a b r q ∧
    (∀ x y, x ∈ boundaryDiffusionGraph r₀ r₁ a b r q →
      y ∈ boundaryDiffusionGraph r₀ r₁ a b r q → x + y ∈ boundaryDiffusionGraph r₀ r₁ a b r q) ∧
    (∀ (c : ℝ) x, x ∈ boundaryDiffusionGraph r₀ r₁ a b r q →
      c • x ∈ boundaryDiffusionGraph r₀ r₁ a b r q) ∧
    ((1 : C(Set.Icc r₀ r₁, ℝ)), (0 : C(Set.Icc r₀ r₁, ℝ))) ∈
      boundaryDiffusionGraph r₀ r₁ a b r q := by sorry
