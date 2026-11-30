-- Prove2me | Theorems.hex_7b.hex_fc.Thm_CorrelatedAuctionComplexity_Main_MemL_UL_poly
-- name    : CorrelatedAuctionComplexity.Main.MemL.UL_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:34:11.759056+00:00
-- url     : https://prove2.me/theorems/7bfcbbd0-3df6-4073-bd6a-952fb7ae7a12
-- title:
--   Exact conditional utilities of a DFPA are polynomial-time computable
-- statement:
--   Given the packed description of a discrete first-price auction with correlated prior (DFPA), the list of its clones $(i,v)$ (bidder $i$ with type $v$) and a rational profile vector $\sigma$ indexed by (clone, bid), the list of all conditional pure-bid utilities
--   $$u_{i,v}(b)=\frac{\sum_{d:\,v^d_i=v}\mathcal D(v^d)\,(v-b)\sum_{k}D^{(d)}_k/(k+1)}{\sum_{d:\,v^d_i=v}\mathcal D(v^d)},$$
--   one entry per (clone, bid), is computable in polynomial time. Here $D^{(d)}_k$ is the tie distribution of the other bidders in atom $d$, computed by the recurrence $D_{r,k}=\ell_rD_{r-1,k}+t_rD_{r-1,k-1}$ with $\ell_r,t_r$ the probabilities that bidder $r$ bids below, respectively exactly, $b$ (each entry capped at a size bound).
--
--   This is the algorithmic half of Lemma 15: expected utilities can be evaluated exactly in polynomial time, which both the fixed-point map and the equilibrium checker require.
--
--   **Formalization Note** The list-level objects are those of the definition `CorrelatedAuctionComplexity_Main_MemL`; a DFPA instance is read from the packed natural-number list `nsOf s` of its binary encoding $s$.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Lemma 15 (p. 19–20)

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL
open Turing.MultiTapeTM

theorem UL_poly : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℚ)) × List ℚ => UL p.1.1 p.1.2 p.2)
    (encPair (encPair (encList encNat) (encList (encPair encNat Encoding.encRat))) (encList Encoding.encRat))
    (encList Encoding.encRat) := by sorry

end CorrelatedAuctionComplexity.Main.MemL
