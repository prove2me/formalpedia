-- Prove2me | Theorems.hex_ae.hex_2c.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_dagCheck_poly
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.dagCheck_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:12:44.461023+00:00
-- url     : https://prove2.me/theorems/ae2cfd34-3f69-5baf-889c-5d8cbb807fa4
-- title:
--   The DAG equilibrium checker runs in polynomial time
-- statement:
--   For every fixed exponent $k$, the function $(x,y)\mapsto\mathrm{dagCheck}_k(x,y)$ is computable in polynomial time by a multi-tape Turing machine (Complexitylib's `ComputableInPolyTime`, input a pair of bit strings, output a Boolean).
--
--   All loops of the checker have polynomially many rounds ($V^2$ rank rounds, $V$ Bellman–Ford rounds, quadratic nested scans), and all intermediate numbers have polynomially many bits: ranks are at most $V^2$, Bellman–Ford values are bounded by the cap $M$, and the scaled weights are products of polynomially many input numbers.
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck
open Turing.MultiTapeTM

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem dagCheck_poly (k : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => dagCheck k p.1 p.2)
      (encPair encBits encBits) encBool := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
