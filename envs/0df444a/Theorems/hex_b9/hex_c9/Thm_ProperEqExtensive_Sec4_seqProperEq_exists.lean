-- Prove2me | Theorems.hex_b9.hex_c9.Thm_ProperEqExtensive_Sec4_seqProperEq_exists
-- name    : ProperEqExtensive.Sec4.seqProperEq_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:09:38.259055+00:00
-- url     : https://prove2.me/theorems/b9c992bf-5ca9-557e-826c-10ea26904091
-- title:
--   Existence of $\varepsilon$-sequentially proper equilibria for all $\varepsilon$ yields a sequentially proper equilibrium
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form, with player $i$'s sequence-form polytope $X_i$. Suppose that for every $\varepsilon>0$ the game has an $\varepsilon$-sequentially proper equilibrium: a profile $x$ in which every player plays an $\varepsilon$-sequentially proper best response to its utility vector, i.e. $x_i\in X_i$ is fully mixed and $x_i[\sigma]\le\varepsilon\,x_i[\sigma']$ whenever $u_i^\ast(\sigma)<u_i^\ast(\sigma')$. Then $\Gamma$ has a sequentially proper equilibrium:
--
--   $$\exists\,x^\ast\ \text{and}\ \varepsilon^{(t)}>0,\ \varepsilon^{(t)}\to0,\ x^{(t)}\to x^\ast\ \text{with each}\ x^{(t)}\ \text{an}\ \varepsilon^{(t)}\text{-sequentially proper equilibrium}.$$
--
--   This is the compactness step behind the definition of sequentially proper equilibria (Section 4): the product $\prod_i X_i$ is compact, since each $X_i$ is closed and bounded (every sequence-form coordinate lies in $[0,1]$). So any sequence of $\tfrac1{t+1}$-sequentially proper equilibria has a convergent subsequence, and its limit is the required equilibrium.
--
--   **Formalization Note** `EFG.IsSeqProperEq` asks for a sequence $(x^{(t)},\varepsilon^{(t)})$ with $\varepsilon^{(t)}>0$, $\varepsilon^{(t)}\to0$, $x^{(t)}\to x^\ast$ in the product topology, and each $x^{(t)}$ satisfying `EFG.IsEpsSeqProperEq`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 10 (PDF p. 12): definition of sequentially proper equilibrium as a limit point of eps-sequentially proper equilibria as eps -> 0; compactness of the sequence-form polytope (Section 2.1).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperEq_exists (Γ : EFG) (h : ∀ ε : ℝ, 0 < ε → ∃ x, Γ.IsEpsSeqProperEq ε x) :
    ∃ x, Γ.IsSeqProperEq x := by sorry

end ProperEqExtensive.Sec4
