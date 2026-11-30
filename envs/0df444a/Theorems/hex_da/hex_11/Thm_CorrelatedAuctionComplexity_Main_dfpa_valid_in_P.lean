-- Prove2me | Theorems.hex_da.hex_11.Thm_CorrelatedAuctionComplexity_Main_dfpa_valid_in_P
-- name    : CorrelatedAuctionComplexity.Main.dfpa_valid_in_P
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:34.68096+00:00
-- url     : https://prove2.me/theorems/da112f1a-a757-5730-b72e-b283b73ff378
-- title:
--   Valid DFPA instances are polynomial-time recognizable
-- statement:
--   For every fixed rational $\varepsilon>0$, the set of valid instances of the DFPA search problem is in $\mathrm{P}$: one can decide in polynomial time whether a bit string is the canonical record of a DFPA with at least one bidder, a bid set $B\subseteq[0,1]$ containing $0$, and a prior given by distinct value vectors in $[0,1]^n$ with positive rational masses summing to $1$.
--
--   This is one of the conditions in the definition of a polynomially balanced, polynomially verifiable total search problem, required for membership in PPAD.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1 (STOC 2027 #324), Section 3.1 (input format of a DFPA with correlated priors)

import Definitions.hex_ea.hex_86.Def_CorrelatedAuctionComplexity_Main_SearchProblems

set_option autoImplicit false

theorem CorrelatedAuctionComplexity.Main.dfpa_valid_in_P (ε : ℚ) (hε : 0 < ε) :
    {s | (CorrelatedAuctionComplexity.Main.dAuctionSearch ε).valid s} ∈ CookPvsNP.P Bool := by sorry
