-- Prove2me | Theorems.hex_c0.hex_a3.Thm_NetworkEquilibriumCLS_LinearNash_Diss_final_cases
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.final_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:52:43.437047+00:00
-- url     : https://prove2.me/theorems/c0a3b74a-e991-5dc5-8cd1-652c8afaeb90
-- title:
--   Final case analysis of Theorem 4.4.2
-- statement:
--   Let $D$ be a NOR circuit in the normal form of p.98 (`NorCkt.WF`, `NorCkt.Spec`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be a robust local optimum of $G_C$ (`BNet.RobustOpt`). Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node, $1$ (black) meaning the colour of the constant $T$, and $\bar\kappa=1-\kappa$ for $\kappa\in\{0,1\}$. Node names follow Figures 4.4–4.10 of the dissertation.
--
--   The concluding case analysis of the proof of Theorem 4.4.2. Let $x^\kappa$ be the input vector of copy $\kappa$ (`inX D c κ`), $C(x)$ the value computed by $D$ and $w(x)$ its better-neighbour output (`NorCkt.nb1`).
--
--   1. (p.116) If $\mathrm{col}(y^\kappa_1)=1$ then $\mathrm{col}(y^\kappa_0)=1$.
--   2. (p.116, case $(y^\kappa_1,y^{\bar\kappa}_1)=(0,1)$) If $\mathrm{col}(y^\kappa_1)=0$, $\mathrm{col}(y^{\bar\kappa}_1)=1$, $\mathrm{col}(d^{\bar\kappa})=0$ and $\mathrm{col}(u^\kappa)=1$, then $\mathrm{col}(u^{\bar\kappa})=1$ (Type 10 biases $u^{\bar\kappa}$ to black).
--   3. (pp.116–117, case $(1,1)$) If $\mathrm{col}(y^0_1)=\mathrm{col}(y^1_1)=1$ then $C(x^0)=C(x^1)$.
--   4. (pp.117–118, case $(1,1)$ with $C(x^0)=C(x^1)$) If moreover $C(x^0)=C(x^1)$, then $w(x^0)=x^1$.
--
--   Together with Lemmas 4.4.3 and 4.4.20–4.4.24 this rules out the cases where $y^0_1$ or $y^1_1$ is white, and in the remaining case shows that $x^0$ is a local optimum of $C$, since $w(x^0)$ has the same value as $x^0$.
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: concluding case analysis, pp.115–118

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.final_cases (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    (∀ κ < 2, BNet.blk c (vy D κ 1) = true → BNet.blk c (vy D κ 0) = true) ∧
      (∀ κ < 2, BNet.blk c (vy D κ 1) = false → BNet.blk c (vy D (1 - κ) 1) = true →
        BNet.blk c (vd (1 - κ)) = false → BNet.blk c (vU κ) = true → BNet.blk c (vU (1 - κ)) = true) ∧
      (BNet.blk c (vy D 0 1) = true → BNet.blk c (vy D 1 1) = true →
        D.value (inX D c 0) = D.value (inX D c 1)) ∧
      (BNet.blk c (vy D 0 1) = true → BNet.blk c (vy D 1 1) = true →
        D.value (inX D c 0) = D.value (inX D c 1) → D.nb1 (inX D c 0) = inX D c 1) := by sorry
