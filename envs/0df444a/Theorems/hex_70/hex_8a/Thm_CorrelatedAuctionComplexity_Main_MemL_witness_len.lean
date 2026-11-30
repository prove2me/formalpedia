-- Prove2me | Theorems.hex_70.hex_8a.Thm_CorrelatedAuctionComplexity_Main_MemL_witness_len
-- name    : CorrelatedAuctionComplexity.Main.MemL.witness_len
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:45.911045+00:00
-- url     : https://prove2.me/theorems/708a8ff2-f8a5-50d8-ae8c-86be0fbe2525
-- title:
--   The answer of the membership reduction has polynomial length
-- statement:
--   Let $s$ encode a well-formed DFPA and $\varepsilon>0$. For every grid point $z$ of the cube used by the membership reduction (coordinates $\min\{1,(D+1)\lambda/M\}$ with integers $0\le\lambda\le M$), the encoding of the normalised profile $\rho(z)$ has length at most
--   $$\bigl(|s|+|\mathrm{enc}(\varepsilon)|+2\bigr)^6.$$
--
--   So the equilibria produced by the reduction respect the polynomial witness bound of the search problem.
--
--   **Formalization Note** The list-level objects are those of the definition `CorrelatedAuctionComplexity_Main_MemL`; a DFPA instance is read from the packed natural-number list `nsOf s` of its binary encoding $s$.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Section 3.1 (witness bound)

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL

theorem witness_len (ε : ℚ) (hε : 0 < ε) (s : List Bool) (n : ℕ) (A : DFPA (Fin n))
    (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (z : List ℚ)
    (hz : z.length = dimOf s)
    (hgrid : ∀ i < dimOf s, ∃ l : ℕ, l ≤ MOf ε s ∧
      z.getD i 0 = min 1 (((dimOf s : ℚ) + 1) * (l : ℚ) / (MOf ε s : ℚ))) :
    (ansOf ε s z).length ≤ witnessBound s ε := by sorry

end CorrelatedAuctionComplexity.Main.MemL
