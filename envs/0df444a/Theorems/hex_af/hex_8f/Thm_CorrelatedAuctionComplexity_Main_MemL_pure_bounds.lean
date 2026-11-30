-- Prove2me | Theorems.hex_af.hex_8f.Thm_CorrelatedAuctionComplexity_Main_MemL_pure_bounds
-- name    : CorrelatedAuctionComplexity.Main.MemL.pure_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:48.129157+00:00
-- url     : https://prove2.me/theorems/af8fa59d-7f1b-55ca-bff8-b2ff87066246
-- title:
--   Range of conditional utilities in a DFPA
-- statement:
--   Let $A$ be a well-formed DFPA (values and bids in $[0,1]$) and $\beta$ a legal profile. For every bidder $i$, type $v$ and bid $b$, the conditional expected utility $u_{i,v}(b;\beta)$ of deviating to $b$ satisfies
--   1. $0\le u_{i,v}(b;\beta)\le 1$ if $b\le v$;
--   2. $u_{i,v}(b;\beta)\le 0$ if $b>v$ (overbidding never pays).
--
--   In particular deviations to overbids are dominated by bidding $0$.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Definition 3 (first-price payoffs with values in [0,1])

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL

theorem pure_bounds {n : ℕ} (A : DFPA (Fin n)) (hwf : A.WellFormed 1) (β : A.Profile)
    (hβ : A.Legal β) (i : Fin n) (v : A.TypeAt i) (b : A.Bid) :
    (b.val ≤ v.val → 0 ≤ A.pureUtility β i v b ∧ A.pureUtility β i v b ≤ 1) ∧
    (v.val < b.val → A.pureUtility β i v b ≤ 0) := by sorry

end CorrelatedAuctionComplexity.Main.MemL
