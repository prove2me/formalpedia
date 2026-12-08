-- Prove2me | Theorems.hex_4a.hex_6f.Thm_SignedLaplacianCore_biclique_bal_odd_chain
-- name    : SignedLaplacianCore.biclique_bal_odd_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:38:13.366914+00:00
-- url     : https://prove2.me/theorems/4a6f0194-ffbd-5879-af5a-5c335fe2b237
-- title:
--   Biclique bal odd chain: 10. Single-negative-edge balanced (K_{a,a}, K_{1,1}^-) divisibility chains
-- statement:
--   10. Single-negative-edge balanced (K_{a,a}, K_{1,1}^-) divisibility chains.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianCore.biclique_bal_odd_chain` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L86-L93

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.biclique_bal_odd_chain (a : Nat) :
    a ∣ (4 * a * (a - 1) * (a - 1)) := by sorry
