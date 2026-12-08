-- Prove2me | Theorems.hex_74.hex_0a.Thm_SignedLaplacianCore_clique_single_even_chain_1
-- name    : SignedLaplacianCore.clique_single_even_chain_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:23:54.389431+00:00
-- url     : https://prove2.me/theorems/740a2871-0b41-57b3-a760-b59113fe64a2
-- title:
--   Clique single even chain 1 (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.clique_single_even_chain_1` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L48-L50

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.clique_single_even_chain_1 (k : Nat) :
    2 ∣ (2 * k) := by sorry
