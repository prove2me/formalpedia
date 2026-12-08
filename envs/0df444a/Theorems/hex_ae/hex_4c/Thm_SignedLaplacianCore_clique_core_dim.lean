-- Prove2me | Theorems.hex_ae.hex_4c.Thm_SignedLaplacianCore_clique_core_dim
-- name    : SignedLaplacianCore.clique_core_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:17:03.111639+00:00
-- url     : https://prove2.me/theorems/ae4ca6f6-3016-5922-9c5d-aef46dd21bda
-- title:
--   Clique core dim: 3. Clique-frustrated (K_n, K_m^-) core reduction dimension balance (m >= 2, n - m >= 2)
-- statement:
--   3. Clique-frustrated (K_n, K_m^-) core reduction dimension balance (m >= 2, n - m >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianCore.clique_core_dim` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L29-L32

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.clique_core_dim (n m : Nat) (hm : 2 ≤ m) (hnm : m + 2 ≤ n) :
    (m - 2) + (n - m - 2) + 4 = n := by sorry
