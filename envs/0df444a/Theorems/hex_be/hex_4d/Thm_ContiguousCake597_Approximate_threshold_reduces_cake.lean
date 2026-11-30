-- Prove2me | Theorems.hex_be.hex_4d.Thm_ContiguousCake597_Approximate_threshold_reduces_cake
-- name    : ContiguousCake597.Approximate.threshold_reduces_cake
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:39:13.736651+00:00
-- url     : https://prove2.me/theorems/be4db88a-7ea5-4c20-b99f-943031e43d37
-- title:
--   Threshold games reduce to unary restricted cake cutting (§3)
-- statement:
--   Finding a $\tfrac1{12}$-approximate equilibrium of a threshold game whose vertices have indegree and outdegree at most two reduces, by a polynomial-time search reduction, to the cake-cutting problem with unary precision and restricted densities:
--   $$\tfrac1{12}\text{-ThresholdGameNE (degrees}\le2)\ \le_p\ \mathcal C_{\mathrm{unary},\mathrm{restricted}}.$$
--
--   The instance map sends a game on $s$ players to the normalized target instance of §3.1 ($N=32(s+1)^2$ agents, densities with values $\lambda,2\lambda$ for $\lambda=L/(L+6)$ and at most six breakpoints, precision $\varepsilon=1/(8000N^4)$ in unary). The answer map reads the cuts $\theta_j$ of any $\varepsilon$-envy-free allocation, rescales them by $L=40N^2$, and outputs
--   $$z_v=\mathrm{clip}\Big(L\theta_{a_v}-a_vB+\tfrac{13}2\Big)\qquad(v\in[s]),$$
--   which by Lemmas 5–9 is a $\tfrac1{12}$-approximate equilibrium, whatever the assignment of pieces to agents.
--
--   **Formalization Note** The threshold problem is the public `HZTractability.ThresholdDeg2` at $\kappa=1/12$ (instances: $0/1$ adjacency matrices with in- and outdegrees at most two; answers: rational threshold solutions).
-- source:
--   Kawase, Roy, Sanpui, PPAD-Completeness of Contiguous Envy-Free Cake Cutting with Additive Valuations, STOC 2027 submission #597 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/597.pdf, §3, proof of Theorem 1 on printed p.11 (hardness part), with the construction of §3.1, printed pp.5–8

import Definitions.hex_5d.hex_35.Def_ContiguousCake597_Approximate_Search
import Definitions.hex_b7.hex_78.Def_HZTractability_ThresholdDeg2

namespace ContiguousCake597.Approximate

theorem threshold_reduces_cake :
    CardinalMatching.SearchReduces (HZTractability.ThresholdDeg2 (1/12))
      (CakeProblem .unary true) := by sorry

end ContiguousCake597.Approximate
