-- Prove2me | Theorems.hex_c0.hex_ed.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_16_19
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_16_19
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:16.427415+00:00
-- url     : https://prove2.me/theorems/c0ed2d13-3f4e-4f97-bd5e-652d7bf98cfd
-- title:
--   Lemmas 4.4.16–4.4.19: gate subgraphs in transition mode
-- statement:
--   Let $D$ be a NOR circuit in the normal form of p.98 (`NorCkt.WF`, `NorCkt.Spec`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be a robust local optimum of $G_C$ (`BNet.RobustOpt`). Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node, $1$ (black) meaning the colour of the constant $T$, and $\bar\kappa=1-\kappa$ for $\kappa\in\{0,1\}$. Node names follow Figures 4.4–4.10 of the dissertation.
--
--   Lemma 4.4.16 with Claims 4.4.17–4.4.19 of the dissertation. Let $\kappa\in\{0,1\}$, $1\le i\le N$, let $I_1,I_2$ be the inputs of $g^\kappa_i$, and assume $\mathrm{col}(y^\kappa_{2i+1})=1$. Then:
--
--   1. (Claim 4.4.17) $\mathrm{col}(\alpha^\kappa_{i,1})=\neg\mathrm{col}(I_1)$ and $\mathrm{col}(\alpha^\kappa_{i,2})=\neg\mathrm{col}(I_2)$.
--
--   If moreover $\mathrm{col}(y^\kappa_{2i-1})=0$, then:
--
--   2. (Claim 4.4.17) $\mathrm{col}(\beta^\kappa_{i,1})=\mathrm{col}(I_1)$ and $\mathrm{col}(\beta^\kappa_{i,2})=\mathrm{col}(I_2)$.
--   3. (Claim 4.4.18) $\mathrm{col}(\beta^\kappa_{i,3})=\mathrm{col}(I_1)\vee\mathrm{col}(I_2)$.
--   4. (Claim 4.4.19 and Lemma 4.4.16) If $g^\kappa_i$ is correct, then $\mathrm{col}(\gamma^\kappa_{i,1})=\mathrm{col}(\gamma^\kappa_{i,2})=1$, $\mathrm{col}(\gamma^\kappa_{i,3})=0$, and $z^\kappa_{2i},y^\kappa_{2i},z^\kappa_{2i+1}$ have the colours to which Type 9 biases them: $\mathrm{col}(z^\kappa_{2i})=\mathrm{col}(z^\kappa_{2i+1})=U$ and $\mathrm{col}(y^\kappa_{2i})=\neg U$, where $U$ is the Type 9 condition `unnat9 D c κ`.
--   5. (Claim 4.4.19) If $g^\kappa_i$ is not correct, then each of the pairs $\{u^\kappa_{i,2},u^\kappa_{i,3}\}$, $\{u^\kappa_{i,6},u^\kappa_{i,7}\}$, $\{u^\kappa_{i,10},u^\kappa_{i,11}\}$ contains a node of the colour of $g^\kappa_i$, so flipping $g^\kappa_i$ does not decrease the cut by a weight of Type 3 of its own subgraph.
--
--   These describe the gadget $S^\kappa_i$ in its transition mode ($y_{2i+1}$ natural, $y_{2i-1}$ unnatural).
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: Lemma 4.4.16 with Claims 4.4.17–4.4.19, pp.111–113

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_16_19 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.N → BNet.blk c (vy D κ (2 * i + 1)) = true →
      (BNet.blk c (vg D κ i 1) = !refBlk D c κ (D.inp i).1 ∧
        BNet.blk c (vg D κ i 2) = !refBlk D c κ (D.inp i).2) ∧
      (BNet.blk c (vy D κ (2 * i - 1)) = false →
        BNet.blk c (vg D κ i 3) = refBlk D c κ (D.inp i).1 ∧
        BNet.blk c (vg D κ i 4) = refBlk D c κ (D.inp i).2 ∧
        BNet.blk c (vg D κ i 5) = (refBlk D c κ (D.inp i).1 || refBlk D c κ (D.inp i).2) ∧
        (gateOK D c κ i →
          BNet.blk c (vg D κ i 6) = true ∧ BNet.blk c (vg D κ i 7) = true ∧ BNet.blk c (vg D κ i 8) = false ∧
          BNet.blk c (vz D κ (2 * i)) = unnat9 D c κ ∧ BNet.blk c (vy D κ (2 * i)) = !unnat9 D c κ ∧
          BNet.blk c (vz D κ (2 * i + 1)) = unnat9 D c κ) ∧
        (¬ gateOK D c κ i →
          (BNet.blk c (vg D κ i 10) = BNet.blk c (vg D κ i 0) ∨ BNet.blk c (vg D κ i 11) = BNet.blk c (vg D κ i 0)) ∧
          (BNet.blk c (vg D κ i 14) = BNet.blk c (vg D κ i 0) ∨ BNet.blk c (vg D κ i 15) = BNet.blk c (vg D κ i 0)) ∧
          (BNet.blk c (vg D κ i 18) = BNet.blk c (vg D κ i 0) ∨ BNet.blk c (vg D κ i 19) = BNet.blk c (vg D κ i 0)))) := by sorry
