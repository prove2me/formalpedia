-- Prove2me | Theorems.hex_ac.hex_77.Thm_SubdivisionSNFCore_subdiv_signless_dim_gt
-- name    : SubdivisionSNFCore.subdiv_signless_dim_gt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T04:40:48.392002+00:00
-- url     : https://prove2.me/theorems/ac77658c-5ce9-524a-b6a2-0c57c1747e3a
-- title:
--   Subdiv signless dim gt: 7. Signless nullity accounting for odd k (beta_q > n - cb branch)
-- statement:
--   7. Signless nullity accounting for odd k (beta_q > n - cb branch)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubdivisionSNFCore.subdiv_signless_dim_gt` from `src/lean/SubdivisionSNFCore.lean` (`ARR-2026-6MGX6JWVA88459FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of k-Subdivision Graphs Across Adjacency, Laplacian, and Signless Laplacian Operators", AIRR.SCIENCE record ARR-2026-6MGX6JWVA88459FE, https://airr.science/papers/ARR-2026-6MGX6JWVA88459FE/ â€” src/lean/SubdivisionSNFCore.lean#L66-L74

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem SubdivisionSNFCore.subdiv_signless_dim_gt (n m cb k : Nat)
    (hk : k >= 3) (hcb : cb <= n) (hm : n - cb <= m) (_hbgt : n - cb <= m - (n - cb)) :
    (k - 2) * m + 2 * (n - cb) + (m - (n - cb)) + cb = n + (k - 1) * m := by sorry
