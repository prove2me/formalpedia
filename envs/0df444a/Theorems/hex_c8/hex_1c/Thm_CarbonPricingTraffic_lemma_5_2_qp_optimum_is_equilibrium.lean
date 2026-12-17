-- Prove2me | Theorems.hex_c8.hex_1c.Thm_CarbonPricingTraffic_lemma_5_2_qp_optimum_is_equilibrium
-- name    : CarbonPricingTraffic.lemma_5_2_qp_optimum_is_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:10:36.975562+00:00
-- url     : https://prove2.me/theorems/c81c9406-6ed4-5332-a9b7-d850868a9a74
-- title:
--   Lemma 5.2: optimal solutions of $(\mathrm{QP}_\lambda)$ are Wardrop equilibria
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with commodities $I$, demands $d_i>0$, edge travel times $c^0_e$ that are continuous, strictly increasing and piecewise affine with breakpoints $0=\sigma_{e,0}<\sigma_{e,1}<\dots<\sigma_{e,K}$ and slopes $a_{e,k}>0$, nonnegative edge externalities $g_e$, and priced edge costs $c^\lambda_e(z)=c^0_e(z)+g_e\lambda$. Fix a price $\lambda\ge0$ and consider the segment quadratic program
--   $$
--   (\mathrm{QP}_\lambda)\qquad \min_{x,y}\ \sum_{e\in E}\sum_{k=0}^{K}\Big(\frac{a_{e,k}}{2}y_{e,k}^2+c^\lambda_e(\sigma_{e,k})\,y_{e,k}\Big)
--   $$
--   subject to $x\in F$ (a feasible path flow), $x_e=\sum_{k=0}^K y_{e,k}$ for every edge $e$, $0\le y_{e,k}\le \sigma_{e,k+1}-\sigma_{e,k}$ for $k<K$, and $y_{e,K}\ge0$.
--
--   **Claim.** If $(x,y)$ is an optimal solution of $(\mathrm{QP}_\lambda)$, then $x$ is a Wardrop equilibrium for the costs $c^\lambda$, i.e. $x\in WE(\lambda)$: every path $p$ of a commodity $i$ with $x_{i,p}>0$ satisfies
--   $$
--   \sum_{e\in p}c^\lambda_e(x_e)\ \le\ \sum_{e\in q}c^\lambda_e(x_e)\qquad\text{for every path } q \text{ of commodity } i.
--   $$
--
--   This is the structural half of Lemma 5.2: combined with a polynomial-time algorithm for convex quadratic programs it yields the polynomial-time computation of a Wardrop equilibrium at a rational price, which is the subroutine of the algorithm of Theorem 5.2.
--
--   **Formalization Note.** Paths are simple paths encoded as edge lists, and $x_e$ is the edge load of the path flow. The program's data are the definitions `sigma`, `segCap`, `segCost`, `qpFeasible`, `qpObj` of the imported definition file; optimality is stated as $\mathrm{obj}(z)\le\mathrm{obj}(z')$ for all feasible $z'$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.2 and its proof, pp. 27-28 (program (QP_λ), claim (11), and 'a solution of (QP_λ) also minimizes the Beckmann potential')

import Mathlib
import Definitions.hex_9b.hex_21.Def_CarbonPricingTraffic_SegmentQP

namespace CarbonPricingTraffic

/-- Lemma 5.2, structural part (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.2, pp. 27–28): the path flow of every
optimal solution of the segment quadratic program `(QP_λ)` is a Wardrop equilibrium for the
priced costs `c^λ`. -/
theorem lemma_5_2_qp_optimum_is_equilibrium (N : PANetwork) (hN : N.WellFormed) (t : ℝ)
    (ht : 0 ≤ t) (z : N.PFlow × (Fin N.nE → Fin (N.K + 1) → ℝ)) (hz : z ∈ N.qpFeasible hN)
    (hopt : ∀ z' ∈ N.qpFeasible hN, N.qpObj t z.2 ≤ N.qpObj t z'.2) :
    z.1 ∈ N.WEq hN t := by sorry

end CarbonPricingTraffic
