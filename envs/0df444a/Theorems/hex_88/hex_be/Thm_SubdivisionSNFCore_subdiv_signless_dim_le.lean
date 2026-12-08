-- Prove2me | Theorems.hex_88.hex_be.Thm_SubdivisionSNFCore_subdiv_signless_dim_le
-- name    : SubdivisionSNFCore.subdiv_signless_dim_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T04:20:20.343467+00:00
-- url     : https://prove2.me/theorems/88be234f-91ba-5f4f-9373-077e2470297c
-- title:
--   Subdiv signless dim le: 6. Signless nullity accounting for odd k (beta_q <= n - cb branch)
-- statement:
--   6. Signless nullity accounting for odd k (beta_q <= n - cb branch)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubdivisionSNFCore.subdiv_signless_dim_le` from `src/lean/SubdivisionSNFCore.lean` (`ARR-2026-6MGX6JWVA88459FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of k-Subdivision Graphs Across Adjacency, Laplacian, and Signless Laplacian Operators", AIRR.SCIENCE record ARR-2026-6MGX6JWVA88459FE, https://airr.science/papers/ARR-2026-6MGX6JWVA88459FE/ — src/lean/SubdivisionSNFCore.lean#L60-L63

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem SubdivisionSNFCore.subdiv_signless_dim_le (n m cb k : Nat)
    (_hk : k >= 1) (hcb : cb <= n) (hm : n - cb <= m) (hble : m - (n - cb) <= n - cb) :
    (k - 1) * m + ((n - cb) - (m - (n - cb))) + (m - (n - cb)) + cb = n + (k - 1) * m := by sorry
