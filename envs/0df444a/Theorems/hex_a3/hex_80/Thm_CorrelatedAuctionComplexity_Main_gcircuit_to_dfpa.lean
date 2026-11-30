-- Prove2me | Theorems.hex_a3.hex_80.Thm_CorrelatedAuctionComplexity_Main_gcircuit_to_dfpa
-- name    : CorrelatedAuctionComplexity.Main.gcircuit_to_dfpa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:06.202298+00:00
-- url     : https://prove2.me/theorems/a380dea4-652f-5961-a0cb-5bf44c4bb4c8
-- title:
--   Generalized circuits reduce to DFPA with bids $\{0,1/5,2/5\}$
-- statement:
--   For every rational $\varepsilon>0$ there is a polynomial-time search reduction
--   $$ (4\cdot 10^{6}\,\varepsilon)\text{-GCircuit}\;\le_p\;\mathrm{DFPA}_{\varepsilon,\;B=\{0,1/5,2/5\}} ,$$
--   from the bounded-input SUM/NOT generalized-circuit problem at accuracy $4\cdot10^6\varepsilon$ to the problem of computing an $\varepsilon$-approximate mixed Bayes–Nash equilibrium of a discrete first-price auction with correlated prior whose bid set is exactly $\{0,1/5,2/5\}$.
--
--   The reduction composes the source's two constructions: the HDFPA $H$ built from the circuit with COPY, SUM and NOT gadgets ($\Lambda=40$, values $\{1/2,2,3,4\}$, bids $\{0,1\}$), and the shifted DFPA $A_H$ of Section 5.1 with $50$ dummy bidders, normalized by dividing bids and values by $5$. An $\varepsilon$-MBNE of the normalized $A_H$ is a $5\varepsilon$-MBNE of $A_H$, which yields a $605\varepsilon$-NE of $H$ (Lemma 17 and the transfer argument), which yields a $6000\cdot605\,\varepsilon=3{,}630{,}000\,\varepsilon$-approximate circuit solution (Section 4.6); the remaining slack absorbs rounding of the answer to a short binary record.
--
--   This is the PPAD-hardness half of Theorem 1 once combined with Theorem 7.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1 (STOC 2027 #324), Sections 4.2–4.6 (construction and Lemmas 12–14) and Section 5.1 (Lemma 17 and the shifted construction), pp. 13–24

import Definitions.hex_ea.hex_86.Def_CorrelatedAuctionComplexity_Main_SearchProblems

set_option autoImplicit false

theorem CorrelatedAuctionComplexity.Main.gcircuit_to_dfpa (ε : ℚ) (hε : 0 < ε) :
    CardinalMatching.SearchReduces (CorrelatedAuctionComplexity.Main.gcircuitSearch (4000000 * ε))
      (CorrelatedAuctionComplexity.Main.dAuctionSearch ε true) := by sorry
