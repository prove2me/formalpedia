-- Prove2me | Theorems.hex_cd.hex_7f.Thm_NetworkEquilibriumCLS_LinearNash_network_expected_payoff
-- name    : NetworkEquilibriumCLS.LinearNash.network_expected_payoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:57:41.359806+00:00
-- url     : https://prove2.me/theorems/cd7fcbb9-9bbc-41f2-9e6c-acdfb5281b1c
-- title:
--   Expected cost in linear network congestion games under independent mixing
-- statement:
--   Let $G$ be a linear network congestion game with edge coefficients $\alpha_e$ and players $1,\dots,N$, and let $\sigma=(\sigma_1,\dots,\sigma_N)$ be a mixed profile: each $\sigma_j$ is a probability distribution on the feasible paths of player $j$, and players choose independently. For an edge $e$ write
--   $$\mu_j(e)=\sum_{Q\ni e}\sigma_j(Q)$$
--   for the probability that player $j$ uses $e$. Then the expected payoff (minus expected cost) of player $i$ is
--   $$\mathbb E_\sigma[-\operatorname{cost}_i]=-\sum_{P}\sigma_i(P)\sum_{e\in P}\alpha_e\Big(1+\sum_{j\ne i}\mu_j(e)\Big).$$
--
--   In particular, the expected cost of a pure deviation $P'$ of player $i$ is $\sum_{e\in P'}\alpha_e(1+\sum_{j\ne i}\mu_j(e))$, an additive edge weight. This identity, which follows from linearity of expectation and independence, underlies the polynomial-time verification of equilibria (a best deviation is a shortest path) and the equilibrium analysis of the network construction in Section 5.
--
--   **Formalization Note** The expectation is the finite sum over all pure path profiles weighted by the product of the players' probabilities (`AGT.expectedPayoff`), and the payoff is minus the path cost.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (p.7): expected cost cost_i(x) and cost_i(P'_i, x_{-i}) under independent path choices

import Mathlib
import Definitions.hex_52.hex_d8.Def_NetworkEquilibriumCLS_LinearNash_Games

open Finset

theorem NetworkEquilibriumCLS.LinearNash.network_expected_payoff (G : NetworkEquilibriumCLS.LinearNash.Network)
    (σ : ∀ i, NetworkEquilibriumCLS.LinearNash.PathAction G i → ℝ) (hσ : AGT.IsMixedProfile σ)
    (i : Fin G.players) :
    AGT.expectedPayoff (NetworkEquilibriumCLS.LinearNash.networkPayoff G) σ i =
      -∑ P : NetworkEquilibriumCLS.LinearNash.PathAction G i, σ i P * ∑ e ∈ P.val, (G.alpha e : ℝ) *
        (1 + ∑ j ∈ univ.erase i, ∑ Q : NetworkEquilibriumCLS.LinearNash.PathAction G j,
          if e ∈ Q.val then σ j Q else 0) := by sorry
