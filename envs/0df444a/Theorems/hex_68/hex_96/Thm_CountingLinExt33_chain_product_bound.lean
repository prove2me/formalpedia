-- Prove2me | Theorems.hex_68.hex_96.Thm_CountingLinExt33_chain_product_bound
-- name    : CountingLinExt33.chain_product_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:17:13.974622+00:00
-- url     : https://prove2.me/theorems/689699a4-d935-4e87-bea3-7356624f1e4a
-- title:
--   §3.1 — $|\mathcal I(P)|\le\prod_i(\ell_i+1)$ for a partition into chains of sizes $\ell_i$
-- statement:
--   Let $V$ be partitioned into chains of sizes $\ell_1,\dots,\ell_b$. Since every antichain contains at most one element of each chain, the bijection between ideals and antichains gives
--   $$|\mathcal I(P)|\le\prod_{i=1}^{b}(\ell_i+1).$$
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.1, p. 3 (display before (1))

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem chain_product_bound (n : ℕ) (P : PartialOrder (Fin n))
    (chains : Finset (Finset (Fin n)))
    (hchain : ∀ c ∈ chains, IsChainSet P c)
    (hdisj : ∀ c ∈ chains, ∀ c' ∈ chains, c ≠ c' → Disjoint c c')
    (hcover : chains.biUnion id = Finset.univ) :
    idealCount P Finset.univ ≤ ∏ c ∈ chains, (c.card + 1) := by sorry

end CountingLinExt33
