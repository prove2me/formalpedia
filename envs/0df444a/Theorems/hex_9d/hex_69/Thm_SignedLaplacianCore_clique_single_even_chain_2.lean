-- Prove2me | Theorems.hex_9d.hex_69.Thm_SignedLaplacianCore_clique_single_even_chain_2
-- name    : SignedLaplacianCore.clique_single_even_chain_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:26:10.937481+00:00
-- url     : https://prove2.me/theorems/9d69c0fa-4a05-513a-80cb-689c333371a0
-- title:
--   Clique single even chain 2 (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.clique_single_even_chain_2` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L52-L54

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.clique_single_even_chain_2 (k : Nat) :
    (2 * k) ∣ ((2 * k - 2) * (2 * k)) := by sorry
