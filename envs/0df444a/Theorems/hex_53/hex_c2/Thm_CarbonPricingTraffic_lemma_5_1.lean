-- Prove2me | Theorems.hex_53.hex_c2.Thm_CarbonPricingTraffic_lemma_5_1
-- name    : CarbonPricingTraffic.lemma_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:25:45.669695+00:00
-- url     : https://prove2.me/theorems/53c221da-23cd-575f-99bb-4afca8ae3b38
-- title:
--   Lemma 5.1 — Wardrop equilibria are characterized by optimal node potentials
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with commodities $i\in I$ (source $s_i$, sink $t_i$, demand $d_i>0$), separable, piecewise affine, continuous, strictly increasing and nonnegative travel times $c^0_e$, and edge externalities $g_e\ge 0$. For a price $\lambda$ write $c^\lambda_e(z)=c^0_e(z)+g_e\lambda$. For a feasible path flow $x$ (on simple $s_i$–$t_i$ paths), $x_e$ denotes the load of edge $e$ and $x_{i,e}=\sum_{p\in P_i,\,e\in p}x_{i,p}$ the flow of commodity $i$ on $e$.
--
--   **Lemma 5.1.** Let $\lambda\ge 0$ and $x\in F$. Then $x\in WE(\lambda)$ if and only if for every commodity $i\in I$ there is a potential vector $\pi^{(i)}=(\pi_{i,v})_{v\in V}\in\mathbb R^V$ such that for every edge $e=vw\in E$
--
--   $$
--   \begin{aligned}
--   c^\lambda_e(x_e)&=\pi_{i,w}-\pi_{i,v} &&\text{if } x_{i,e}>0,\\
--   c^\lambda_e(x_e)&\ge\pi_{i,w}-\pi_{i,v} &&\text{if } x_{i,e}=0.
--   \end{aligned}
--   $$
--
--   This is the node-potential (KKT) characterization of Wardrop equilibria used throughout Section 5. It underlies the polyhedra $P(\mathcal S)$ of Lemma 5.3, the parametric linear programs of Lemma 5.4, and the computation of the equilibrium curve (Theorem 5.1) and of the minimal implementing price (Theorem 5.2).
--
--   **Formalization Note.** Path flows live on simple paths (`SPath`), and $x_{i,e}$ is `ceFlow`. The potentials are not required to be unique; the shortest-path distances $\varphi_{i,v}(\lambda)$ are one valid choice.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 27, Lemma 5.1

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Lemma 5.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Lemma 5.1, p. 27). For every fixed `λ ≥ 0`, a feasible flow `x ∈ F` is a
Wardrop equilibrium if and only if for every commodity `i` there is a potential vector
`π^{(i)} ∈ ℝ^V` with `c^λ_e(x_e) = π_{i,w} − π_{i,v}` if `x_{i,e} > 0` and
`c^λ_e(x_e) ≥ π_{i,w} − π_{i,v}` if `x_{i,e} = 0`, for every edge `e = vw`. -/
theorem lemma_5_1 (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (ht : 0 ≤ t) (x : N.PFlow)
    (hx : x ∈ (N.toInst hN).feasible) :
    x ∈ N.WEq hN t ↔ ∀ i : Fin N.nI, ∃ π : Fin N.nV → ℝ, ∀ e : Fin N.nE,
      (0 < N.ceFlow x (i, e) → N.edgeCost e t (N.load x e) = π (N.head e) - π (N.tail e)) ∧
      (N.ceFlow x (i, e) = 0 → π (N.head e) - π (N.tail e) ≤ N.edgeCost e t (N.load x e)) := by sorry

end CarbonPricingTraffic
