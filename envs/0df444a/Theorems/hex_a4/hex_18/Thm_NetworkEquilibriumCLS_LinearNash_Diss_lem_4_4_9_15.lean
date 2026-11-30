-- Prove2me | Theorems.hex_a4.hex_18.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_9_15
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_9_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:14.260958+00:00
-- url     : https://prove2.me/theorems/a418e49d-cf2f-4f99-b6ae-b0564b1315d0
-- title:
--   Lemmas 4.4.9–4.4.15: incorrect gates and resets
-- statement:
--   Let $D$ be a NOR circuit in the normal form of p.98 (`NorCkt.WF`, `NorCkt.Spec`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be a robust local optimum of $G_C$ (`BNet.RobustOpt`). Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node, $1$ (black) meaning the colour of the constant $T$, and $\bar\kappa=1-\kappa$ for $\kappa\in\{0,1\}$. Node names follow Figures 4.4–4.10 of the dissertation.
--
--   Lemmas 4.4.9 and 4.4.15 with Claims 4.4.10 and 4.4.12 of the dissertation. For $\kappa\in\{0,1\}$ and every gate index $1\le i\le N$, with $I_1,I_2$ the inputs of $g^\kappa_i$:
--
--   1. (Claim 4.4.10) If $\mathrm{col}(z^\kappa_{2i})=0$ then $\mathrm{col}(y^\kappa_{2i-1})=1$.
--   2. (Claim 4.4.12) If $\mathrm{col}(I_1)=0$ then $\mathrm{col}(\delta^\kappa_{i,1})=1$; if $\mathrm{col}(I_2)=0$ then $\mathrm{col}(\delta^\kappa_{i,2})=1$.
--   3. (Lemma 4.4.9) If $g^\kappa_i$ is not correct, i.e. $\mathrm{col}(g^\kappa_i)\ne\neg(\mathrm{col}(I_1)\vee\mathrm{col}(I_2))$, then $\mathrm{col}(z^\kappa_{2i})=1$.
--   4. (Lemma 4.4.15) If $\mathrm{col}(y^\kappa_{2i+1})=0$ then $\mathrm{col}(\alpha^\kappa_{i,1})=\mathrm{col}(\alpha^\kappa_{i,2})=0$ and $\mathrm{col}(\sigma^\kappa_{i,1})=\mathrm{col}(\sigma^\kappa_{i,2})=1$.
--
--   An incorrect gate thus forces the lower part of the $y/z$ chain to its unnatural values, and an unnatural $y^\kappa_{2i+1}$ resets the gate subgraph so that its inputs become indifferent.
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: Lemma 4.4.9 with Claims 4.4.10 and 4.4.12, and Lemma 4.4.15, pp.109–111

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_9_15 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.N →
      (BNet.blk c (vz D κ (2 * i)) = false → BNet.blk c (vy D κ (2 * i - 1)) = true) ∧
      (refBlk D c κ (D.inp i).1 = false → BNet.blk c (vg D κ i 27) = true) ∧
      (refBlk D c κ (D.inp i).2 = false → BNet.blk c (vg D κ i 28) = true) ∧
      (¬ gateOK D c κ i → BNet.blk c (vz D κ (2 * i)) = true) ∧
      (BNet.blk c (vy D κ (2 * i + 1)) = false →
        BNet.blk c (vg D κ i 1) = false ∧ BNet.blk c (vg D κ i 2) = false ∧
        BNet.blk c (vg D κ i 21) = true ∧ BNet.blk c (vg D κ i 22) = true) := by sorry
