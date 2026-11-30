-- Prove2me | Theorems.hex_af.hex_cd.Thm_NetworkEquilibriumCLS_LinearNash_coordination_checkable
-- name    : NetworkEquilibriumCLS.LinearNash.coordination_checkable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:28:43.644668+00:00
-- url     : https://prove2.me/theorems/afcd2777-11bc-4ecf-af3a-f30cb89317c7
-- title:
--   Polynomial-time verification of exact network coordination equilibria
-- statement:
--   For every exponent $k\in\mathbb N$, the checking relation of the length-bounded Network-Coordination-Nash problem is decidable in polynomial time:
--
--   $$\{\,x\#y:\ x\ \text{encodes a binary-action network coordination game with payoffs in }[0,1],\ y\ \text{encodes an exact Nash equilibrium } z\in\mathbb Q^N,\ |y|\le(|x|+1)^k+k\,\}\in\mathrm P.$$
--
--   The check parses the game and the rational vector, verifies $z\in[0,1]^N$, and compares for each player $i$ its expected utility at $z$ with its utilities after switching to the pure actions $0$ and $1$; all quantities are polynomial-size rational expressions.
--
--   This is the verification clause of TFNP membership in Main Theorem 2.
--
--   **Formalization Note** The language is over `Option (Bool ⊕ Bool)` (Cook's checking-relation language with separator `none`), and $\mathrm P$ uses Cook's one-tape machines.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 1.1 (output format of Network-Coordination-Nash, p.2) and Main Theorem 2, membership

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

namespace NetworkEquilibriumCLS.LinearNash

theorem coordination_checkable (k : ℕ) :
    CookPvsNP.checkLang (fun x y => (bounded coordinationSearch k).valid x ∧
      (bounded coordinationSearch k).answer x y) ∈ CookPvsNP.P (Option (Bool ⊕ Bool)) := by sorry

end NetworkEquilibriumCLS.LinearNash
