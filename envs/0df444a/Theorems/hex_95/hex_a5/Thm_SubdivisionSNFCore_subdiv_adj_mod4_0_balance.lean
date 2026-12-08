-- Prove2me | Theorems.hex_95.hex_a5.Thm_SubdivisionSNFCore_subdiv_adj_mod4_0_balance
-- name    : SubdivisionSNFCore.subdiv_adj_mod4_0_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T03:58:49.9981+00:00
-- url     : https://prove2.me/theorems/95a55f60-187b-5330-aa9d-d030c12f6a11
-- title:
--   Subdiv adj mod4 0 balance: 4. Adjacency k = 0 mod 4 dimension balance (zero 2-torsion)
-- statement:
--   4. Adjacency k = 0 mod 4 dimension balance (zero 2-torsion)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubdivisionSNFCore.subdiv_adj_mod4_0_balance` from `src/lean/SubdivisionSNFCore.lean` (`ARR-2026-6MGX6JWVA88459FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of k-Subdivision Graphs Across Adjacency, Laplacian, and Signless Laplacian Operators", AIRR.SCIENCE record ARR-2026-6MGX6JWVA88459FE, https://airr.science/papers/ARR-2026-6MGX6JWVA88459FE/ — src/lean/SubdivisionSNFCore.lean#L40-L48

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem SubdivisionSNFCore.subdiv_adj_mod4_0_balance (n m c k : Nat)
    (hk : k >= 4) (hc : c <= n) (hm : n - c <= m) :
    (k - 2) * m + 2 * (n - c) + (m + 2 * c - n) = n + (k - 1) * m := by sorry
