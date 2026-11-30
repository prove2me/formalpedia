-- Prove2me | Theorems.hex_a6.hex_db.Thm_CorrelatedAuctionComplexity_Main_MemL_decode_bridge
-- name    : CorrelatedAuctionComplexity.Main.MemL.decode_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:50.36904+00:00
-- url     : https://prove2.me/theorems/a6dbed77-fdc6-5b72-80a8-e7f6472f7407
-- title:
--   The list-level reader agrees with the decoded DFPA
-- statement:
--   Let $s$ be the encoding of a well-formed DFPA $A$ with bidders $[n]$, bid set $B$ and prior atoms $v^0,\dots,v^{m-1}$ with masses $\mathcal D(v^d)$. Then the list-level reader applied to $s$ returns $n$, $|B|$ and $m$, the bids in increasing order, the values $v^d_i$ and masses $\mathcal D(v^d)$, and the clone list $(i,v)$ ordered by bidder and then by increasing type, exactly as in the profile encoding of $A$.
--
--   This bridges the computable list representation used by the algorithms with the mathematical object $A$.
--
--   **Formalization Note** The list-level objects are those of the definition `CorrelatedAuctionComplexity_Main_MemL`; a DFPA instance is read from the packed natural-number list `nsOf s` of its binary encoding $s$.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Definition 3 and the binary encoding of DFPA instances (Section 3.1); Definition 18 (clones)

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL

theorem decode_bridge (s : List Bool) (n : ℕ) (A : DFPA (Fin n))
    (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) :
    nOf (nsOf s) = n ∧ kOf (nsOf s) = A.bids.card ∧ mOf (nsOf s) = A.prior.length ∧
    (List.range (kOf (nsOf s))).map (bidAt (nsOf s)) = (ordered A.bids).map Subtype.val ∧
    (∀ (d : Fin A.prior.length) (i : Fin n),
      valAt (nsOf s) d.val i.val = A.prior[d].value i ∧ massAt (nsOf s) d.val = A.prior[d].mass) ∧
    clonesL (nsOf s) = clonesA A := by sorry

end CorrelatedAuctionComplexity.Main.MemL
