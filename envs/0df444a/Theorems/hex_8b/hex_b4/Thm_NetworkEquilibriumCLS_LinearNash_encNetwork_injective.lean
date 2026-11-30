-- Prove2me | Theorems.hex_8b.hex_b4.Thm_NetworkEquilibriumCLS_LinearNash_encNetwork_injective
-- name    : NetworkEquilibriumCLS.LinearNash.encNetwork_injective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:05:01.259505+00:00
-- url     : https://prove2.me/theorems/8bb474e5-3dcc-4260-8bf1-21d3b81e604c
-- title:
--   The encoding of congestion networks is injective
-- statement:
--   The binary encoding of an explicitly given linear network congestion game is injective: if two networks $G,G'$ (vertex count, edge list with tails, heads and rational coefficients $\alpha_e$, and source–sink pairs of the players) have the same code, then they are equal,
--   $$\mathrm{enc}(G)=\mathrm{enc}(G')\ \Longrightarrow\ G=G'.$$
--
--   This lets a reduction identify the network named by an instance string, so that every answer of the target problem refers to the network the reduction built.
--
--   **Formalization Note** The code is `encNetwork`: self-delimiting binary naturals and rationals, list lengths as prefixes.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Theorem 5.1, pp.14-16; Section 1.1 (p.2), input format of Network-Congestion-Nash

import Mathlib
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

open NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.encNetwork_injective :
    ∀ G G' : Network, encNetwork G = encNetwork G' → G = G' := by sorry
