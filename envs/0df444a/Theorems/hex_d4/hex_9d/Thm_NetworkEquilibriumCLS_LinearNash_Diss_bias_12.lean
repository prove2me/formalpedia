-- Prove2me | Theorems.hex_d4.hex_9d.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_12
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.bias_12
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:59.869039+00:00
-- url     : https://prove2.me/theorems/d49d1794-7981-43e0-a5b0-f2c78b8eae51
-- title:
--   Type 12 bias specification
-- statement:
--   Let $D$ be a well-formed NOR circuit (`NorCkt.WF`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be any colouring with $c(T)\ne c(F)$. Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node ($1$ = black = the colour of $T$). A bias entry $(t,\beta)$ on a node means: the gadget pulls the node towards the raw colour $t$ with weight $\beta$.
--
--   Bias specification of the component of Type 12: for $\kappa\in\{0,1\}$, $1\le i\le N$, the nodes $\alpha^\kappa_{i,1},\alpha^\kappa_{i,2},\gamma^\kappa_{i,1},\gamma^\kappa_{i,2},\beta^\kappa_{i,3},\tau^\kappa_{i,1},\tau^\kappa_{i,2},\varphi^\kappa_i$ are pulled to $\mathrm{col}(y^\kappa_{2i+1})$, and $\beta^\kappa_{i,1},\beta^\kappa_{i,2},\gamma^\kappa_{i,3},\sigma^\kappa_{i,1},\sigma^\kappa_{i,2},\pi^\kappa_i,\delta^\kappa_{i,1},\delta^\kappa_{i,2}$ to the opposite colour, each by a single bias of weight $b_{12}$.
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: description of the component of Type 12, p.105

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.bias_12 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (h01 : c 0 ≠ c 1) :
    ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.N →
      (∀ t ∈ [1, 2, 6, 7, 5, 23, 24, 26],
        (dissNet D).biasNbr c (vg D κ i t) = [(rawCol c (BNet.blk c (vy D κ (2 * i + 1))), b12 D)]) ∧
      (∀ t ∈ [3, 4, 8, 21, 22, 25, 27, 28],
        (dissNet D).biasNbr c (vg D κ i t) = [(rawCol c (!BNet.blk c (vy D κ (2 * i + 1))), b12 D)]) := by sorry
