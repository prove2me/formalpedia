-- Prove2me | Theorems.hex_ca.hex_3c.Thm_CorrelatedAuctionComplexity_Main_threshold_to_gcircuit
-- name    : CorrelatedAuctionComplexity.Main.threshold_to_gcircuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:06.831055+00:00
-- url     : https://prove2.me/theorems/ca3cdd88-ac6b-5523-9fb4-9d883c97e613
-- title:
--   Threshold games reduce to bounded-input SUM/NOT generalized circuits
-- statement:
--   Let $\mathrm{Thr}_{\kappa}$ be the threshold-game search problem with in- and out-degrees at most two: given a directed graph $G$ on $n\ge1$ vertices, find $z\in[0,1]^V$ such that for every vertex $v$, writing $s_v=\sum_{u\to v} z_u$,
--   $$ s_v>\tfrac12+\kappa \Rightarrow z_v\le\kappa,\qquad s_v<\tfrac12-\kappa\Rightarrow z_v\ge 1-\kappa .$$
--   Let $\varepsilon\text{-GCircuit}$ be the mission's search problem for simplified generalized circuits with SUM and NOT gates in which every node is an input of at most two gates: find $a\in[0,1+\varepsilon]^V$ with $a_w=\min(a_u+a_v,1)\pm\varepsilon$ for every SUM gate $(u,v,w)$ and $a_w=1-a_u\pm\varepsilon$ for every NOT gate $(u,w)$.
--
--   Then
--   $$\mathrm{Thr}_{1/12}\le_p \tfrac{1}{1000}\text{-GCircuit}$$
--   by a polynomial-time search reduction on Cook's machines.
--
--   Together with the platform reduction from End-of-Line to $\mathrm{Thr}_{1/12}$ this gives Theorem 7 of the source: $\varepsilon$-GCircuit with SUM and NOT gates and bounded input use is PPAD-hard for a constant $\varepsilon>0$.
--
--   **Formalization Note** Each vertex is simulated by a chain of SUM (doubling) and NOT gates computing a steep decreasing threshold of the in-sum; vertices of in-degree zero use a two-gate constant gadget.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1 (STOC 2027 #324), Section 3.3, Theorem 7 (cited from [BGO+23, Theorem 3]); threshold games as in Deligkas–Fearnley–Hollender–Melissourgos, Theorem 4.23

import Definitions.hex_ea.hex_86.Def_CorrelatedAuctionComplexity_Main_SearchProblems
import Definitions.hex_b7.hex_78.Def_HZTractability_ThresholdDeg2

set_option autoImplicit false

theorem CorrelatedAuctionComplexity.Main.threshold_to_gcircuit :
    CardinalMatching.SearchReduces (HZTractability.ThresholdDeg2 (1/12))
      (CorrelatedAuctionComplexity.Main.gcircuitSearch (1/1000)) := by sorry
