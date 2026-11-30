-- Prove2me | Theorems.hex_7b.hex_55.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_8
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.bias_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:52:51.810569+00:00
-- url     : https://prove2.me/theorems/7b553339-7e06-442c-ae15-153c53888cac
-- title:
--   Type 8 bias: $x^\kappa_k \leftarrow \lambda^\kappa_k$
-- statement:
--   Let $D$ be a well-formed NOR circuit (`NorCkt.WF`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be any colouring with $c(T)\ne c(F)$. Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node ($1$ = black = the colour of $T$). A bias entry $(t,\beta)$ on a node means: the gadget pulls the node towards the raw colour $t$ with weight $\beta$.
--
--   Bias specification of the component of Type 8 (simplified as in the definition of `dissNet`): for $\kappa\in\{0,1\}$ and $1\le k\le n$ the only bias on $x^\kappa_k$ pulls it to the colour of $\lambda^\kappa_k$ with weight $b_8$:
--   $$\mathrm{bias}(x^\kappa_k)=\big[(c(\lambda^\kappa_k),\,b_8)\big].$$
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: description of the component of Type 8, p.103

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.bias_8 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (h01 : c 0 ≠ c 1) :
    ∀ κ < 2, ∀ k, 1 ≤ k → k ≤ D.n → (dissNet D).biasNbr c (vx D κ k) = [(c (v7 D κ k 4), b8 D)] := by sorry
